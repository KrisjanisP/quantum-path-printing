module

public import PathPrinting.ShotFraction
public import PathPrinting.ShotPosition
public import PathPrinting.ShotScore
public import PathPrinting.PayContest

@[expose] public section
namespace PathPrinting.Electrical
open Paid

namespace Board
variable {m : ℕ}

abbrev Triple (m : ℕ) := Sample m × Sample m × Sample m

def terms (v : Triple m) : Terms := (frac v.1,frac v.2.1,frac v.2.2)

theorem proper_terms (v : Triple m) : Proper (m+1) (terms v) :=
  ⟨frac_bounds _,frac_bounds _,frac_bounds _⟩

def earlier (a b : Triple m) : Bool := before (terms a) (terms b)

noncomputable def reading (H : ℝ) (v : Triple m) :=
  decodeZ H (signal v.1) (signal v.2.1) (signal v.2.2)

theorem earlier_eq {H : ℝ} (hh : 0 < H) (a b : Triple m) :
    earlier a b = decide (reading H a < reading H b) := by
  rw [earlier,before_eq (proper_terms a) (proper_terms b) hh]
  apply decide_eq_decide.mpr
  simp only [reading,decodeZ,frac_eq,terms,levelAt]

theorem earlier_room (a b : Triple m) :
    side (terms a) (terms b) ≤ 6*(m+1)^6 :=
  side_le (proper_terms a) (proper_terms b)

theorem low_some_iff (a : Fin (m+1)) :
    low (some a) = true ↔ (a.val:ℝ)/m ≤ 5/12 := by
  rw [low_eq]
  exact decide_eq_true_iff

end Board

noncomputable section
namespace Dial
open Board

variable {V I : Type} [Fintype V] [DecidableEq V] (C : Dial V)

/-- A missing count means identical pins. This is different from
measuring a row with no hits, even for zero shots. -/
def sampleRatio (D : SimpleGraph V) (x y : V) (H : ℕ) : Paid (Sample C.P.shots) :=
  if x = y then ret none else (C.countProbe D x y H).send some

theorem sampleRatio_eq (D : SimpleGraph V) (x y : V) (H : ℕ) :
    (C.sampleRatio D x y H).send signal = ratio C.P C.c H C.i D x y := by
  unfold sampleRatio ratio
  by_cases h : x = y
  · simp only [h,↓reduceIte,send_ret,signal]
  · simp only [h,↓reduceIte,send_send]
    exact C.countProbe_eq D x y H

def triplet (D : SimpleGraph V) (x y u : V) (H : ℕ) : Paid (Triple C.P.shots) :=
  (C.sampleRatio D x y H).seq fun a =>
    (C.sampleRatio D x u H).seq fun b =>
      (C.sampleRatio D y u H).send fun c => (a,b,c)

theorem triplet_eq (D : SimpleGraph V) (x y u : V) (H : ℕ) :
    (C.triplet D x y u H).send (reading H) = coordinate C.P C.c H C.i D x y u := by
  unfold coordinate triplet
  simp only [← C.sampleRatio_eq,seq_send,send_seq,send_send,reading]

def orientCounts (D : SimpleGraph V) (x y u v : V) (H : ℕ) (e : D.edgeSet) :=
  let E := D.deleteEdges {e.val}
  (C.countProbe E x y (4*H)).seq fun a =>
    if low (some a) then
      (C.sampleRatio E x u H).send fun b => !low b
    else
      (C.triplet E x y u (16*H)).seq fun b =>
        (C.triplet E x y v (16*H)).send (earlier b)

theorem orientCounts_eq (D : SimpleGraph V) (x y u v : V) {H : ℕ} (hh : 0 < H)
    (e : D.edgeSet) :
    C.orientCounts D x y u v H e = C.orient D x y u v H e := by
  have ht : (0:ℝ) < ((16*H:ℕ):ℝ) := by positivity
  unfold orient compareEnds orientCounts
  dsimp only
  rw [← C.countProbe_eq,seq_send]
  congr 1
  funext a
  simp only [low_some_iff]
  split
  · rw [← C.sampleRatio_eq,send_send]
    exact congrArg (Paid.send _) (funext fun b => high_eq b)
  · rw [← C.triplet_eq,← C.triplet_eq,seq_send]
    congr 1
    funext b
    rw [send_send]
    exact congrArg (Paid.send _) (funext fun c => earlier_eq ht b c)

variable [Fintype I] {G D : SimpleGraph V} {w : Bounds} {d k : ℕ}
  (S : Socket G I) (hk : 0 < k)

def sampleJob (x y : V) (q : ℕ) (t : Permit w G D C.P q) :
    Job (stock S C.c w) d k 0 (C.sampleRatio D x y (2^q)) := by
  unfold sampleRatio
  split
  · exact Job.pure _
  · exact (C.probeJob S hk x y q t).map _

def tripletJob (x y u : V) (q : ℕ) (t : Permit w G D C.P q) :
    Job (stock S C.c w) d k 0 (C.triplet D x y u (2^q)) :=
  (C.sampleJob S hk x y q t).seq fun a =>
    (C.sampleJob S hk x u q t).seq fun b =>
      (C.sampleJob S hk y u q t).map fun c => (a,b,c)

def orientJob (r : Reserve w G D C.P) (x y u v : V) (q : ℕ) (hq : 4+q ≤ 5*w.N)
    (e : D.edgeSet) :
    Job (stock S C.c w) d k 0 (C.orient D x y u v (2^q) e) := by
  rw [← C.orientCounts_eq D x y u v (by positivity)]
  unfold orientCounts
  rw [← show 2^(2+q) = 4*2^q from pow_add 2 2 q]
  apply (C.probeJob S hk x y (2+q) (r.along e (by omega))).seq (b := 0)
  intro a
  split
  · exact (C.sampleJob S hk x u q (r.along e (by omega))).map _
  · rw [← show 2^(4+q) = 16*2^q from pow_add 2 4 q]
    exact (C.tripletJob S hk x y u (4+q) (r.along e hq)).seq fun b =>
      (C.tripletJob S hk x y v (4+q) (r.along e hq)).map (earlier b)

end Dial
end
end PathPrinting.Electrical
