module

public import PathPrinting.ShotCompare
public import PathPrinting.ShotGate

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Paid

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {w : Bounds} {d k : ℕ}

def sharedJob (S : Socket G I) (C : Dial V) (hk : 0 < k)
    (x y : V) (q : ℕ) (t : Permit w G D C.P q) :
    Job (stock S C.c w) d k 0 (C.P.shared C.c (2^q) C.i D x y) :=
  ((probeJob S C hk x y q t).map fun v => (v.val : ℝ) / C.P.shots).same
    (C.countProbe_eq D x y (2^q))

def ratioJob (S : Socket G I) (C : Dial V) (hk : 0 < k)
    (x y : V) (q : ℕ) (t : Permit w G D C.P q) :
    Job (stock S C.c w) d k 0 (ratio C.P C.c (2^q) C.i D x y) := by
  unfold ratio
  split
  · exact Job.pure _
  · exact sharedJob S C hk x y q t

def coordJob (S : Socket G I) (C : Dial V) (hk : 0 < k)
    (x y u : V) (q : ℕ) (t : Permit w G D C.P q) :
    Job (stock S C.c w) d k 0 (coordinate C.P C.c (2^q) C.i D x y u) := by
  unfold coordinate
  exact (ratioJob S C hk x y q t).seq fun _ =>
    (ratioJob S C hk x u q t).seq fun _ =>
      (ratioJob S C hk y u q t).map _

def screenCounts (C : Dial V) (D : SimpleGraph V) (x y u v : V) (H : ℕ)
    (cut : Board.Cut C.P.shots) :=
  (C.countProbe D x v H).seq fun a =>
    (C.countProbe D u y H).send (Board.both cut a)

theorem screenCounts_eq (C : Dial V) (D : SimpleGraph V) (x y u v : V)
    {H : ℕ} (hH : 0 < H) (ρ : ℝ) :
    C.screenCounts D x y u v H (Board.balanceCut C.P.shots ρ) =
      screening C.P C.c H C.i D x y u v ρ := by
  simp only [screenCounts,screening,← C.countProbe_eq,seq_send,send_send]
  congr 1
  funext a
  exact congrArg (Paid.send _) (funext fun b => Board.both_eq ρ a b (by exact_mod_cast hH))

def screenJob (S : Socket G I) (C : Dial V) (hk : 0 < k)
    (x y u v : V) (q : ℕ) (t : Permit w G D C.P q) (ρ : ℝ)
    (cut : Board.Cut C.P.shots := Board.balanceCut C.P.shots ρ)
    (he : cut = Board.balanceCut C.P.shots ρ := by rfl) :
    Job (stock S C.c w) d k 0 (screening C.P C.c (2^q) C.i D x y u v ρ) := by
  rw [← C.screenCounts_eq D x y u v (by positivity),← he]
  exact (C.probeJob S hk x v q t).seq fun a =>
    (C.probeJob S hk u y q t).map (Board.both cut a)

variable [DecidableEq V]

/-- Orient in the deleted graph, then screen in the current graph. -/
def qualifyJob (S : Socket G I) (C : Dial V) (r : Reserve w G D C.P) (hk : 0 < k)
    (x y : V) (q : ℕ) (hq : 4+q ≤ 5*w.N) (R : Rules) (e : D.edgeSet)
    (cut : Board.Cut C.P.shots := Board.balanceCut C.P.shots (margin R.q R.γ))
    (he : cut = Board.balanceCut C.P.shots (margin R.q R.γ) := by rfl) :
    Job (stock S C.c w) d k 0 (C.qualify D x y (2^q) R (some e)) := by
  have h0 : q ≤ 5*w.N := by omega
  simp only [qualify]
  apply Job.seq (a := 0) (b := 0)
  · exact C.orientJob S hk r x y _ _ q hq e
  · intro z
    unfold screenEnd
    exact (screenJob S C hk x y _ _ q (r.current h0) _ cut he).map _

theorem qualifyJob_law (S : Socket G I) (C : Dial V) (r : Reserve w G D C.P) (hk : 0 < k)
    (x y : V) (q : ℕ) (hq : 4+q ≤ 5*w.N) (R : Rules) (e : D.edgeSet)
    (u v : ℕ) (h : u ≤ v) :
    ((qualifyJob S C r hk (d := d) x y q hq R e).code.run u v).law =
      (stretch k (C.qualify D x y (2^q) R (some e))).timeout (v-u) :=
  Job.run_law _ u v h

end PathPrinting.Electrical.Dial
