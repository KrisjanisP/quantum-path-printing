module

public import PathPrinting.Attempt
public import PathPrinting.SearchCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

/-- Calibration has its own stream. Each round has slots for the two
disconnection tests, the scale search, and each individual attempt. -/
abbrev Phase (V : Type) [Fintype V] (k : ℕ) :=
  Option (Fin (rounds V) × (Fin 3 ⊕ Fin k))

abbrev FreshTest (k : ℕ) := Phase V k × Q.Test
abbrev FreshRow := Fin (rounds V) × Q.Row
abbrev Observations (k : ℕ) := Q.FreshTest k → ℝ
abbrev Samples := Q.FreshRow → ℕ → Option G.edgeSet

def slice {k : ℕ} (e : Q.Observations k) (p : Phase V k) : Q.Estimates :=
  fun t => e (p,t)

def Sound {k : ℕ} (e : Q.Observations k) : Prop :=
  ∀ p, Q.Accurate (Q.slice e p)

def Covers (k : ℕ) (ω : Q.Samples) : Prop :=
  ∀ r, ∃ t < k, ω r t ∈ Q.desired r.2

def ask {k : ℕ} (e : Q.Observations k) (i : Q.Clock)
    (f : ℕ) (left : Bool) (x y : V) : Bool := by
  classical
  exact if x = y then false else
    if hf : f < rounds V then
      Q.hit (Q.slice e (some (⟨f,hf⟩,.inl (if left then 1 else 0)))) i x y
    else false

def ladder {k : ℕ} (e : Q.Observations k) (f : Fin (rounds V)) :=
  Q.slice e (some (f,.inl 2))

/-- The default outside the retry limit is unreachable. The two
endpoint tests and three length readings use one small local table:
equal requests within an attempt can share their answer. -/
def trial {k : ℕ} (e : Q.Observations k) (f : Fin (rounds V)) (t : ℕ) :=
  Q.slice e (if ht : t < k then some (f,.inr ⟨t,ht⟩) else none)

def checkDraw {k : ℕ} (e : Q.Observations k) (i : Q.Clock)
    (f : Fin (rounds V)) (j : Q.Scale) (x y : V) (z : ℕ × Option G.edgeSet) :=
  Q.attempt (Q.trial e f z.1) i j x y z.2

def trySplit {k : ℕ} (e : Q.Observations k) (ω : Q.Samples)
    (i : Q.Clock) (f : ℕ) (x y : V) : Option (V × V) :=
  if hf : f < rounds V then
    let l := (⟨f,hf⟩ : Fin (rounds V))
    let j := Q.scaleAt (Q.ladder e l) i x y
    retry (Q.checkDraw e i l j x y) k (fun t => (t,ω (l,i,j,x,y) t))
  else none

def run {k : ℕ} (e : Q.Observations k) (ω : Q.Samples) (x y : V) :=
  (Q.stop (Q.slice e none)).map fun i =>
    (i, drive Q.P (Q.ask e i) (Q.trySplit e ω i) (rounds V) x y)

variable {k : ℕ} {x y : V}

theorem ask_correct (hQ : Q.Valid) (e : Q.Observations k) (ha : Q.Sound e)
    (i : Q.Clock) (hi : Q.Ready i) (f : ℕ) (hf : f < rounds V) (left : Bool)
    (p : G.Walk x y) (hp : p.IsPath) (hx : G.Reachable Q.root x) :
    Q.ask e i f left x y = false ↔ scan Q.P p = none := by
  classical
  have hr : (Q.remove none).Reachable x y ↔ scan Q.P p = none := by
    rw [scan_none, remove, reachable_deleteEdges_iff_path_avoids hQ.acyclic p hp]
    simp
  rw [← hr, ask]
  by_cases he : x = y
  · subst y
    simp
  rw [ite_eq_right he,dite_eq_left hf,hit,Bool.not_eq_false']
  exact Q.present_correct hQ _ (ha _) i hi none x y hx

theorem trySplit_correct (hQ : Q.Valid) (e : Q.Observations k) (ha : Q.Sound e)
    (ω : Q.Samples) (hh : Q.Covers k ω) (i : Q.Clock) (hi : Q.Ready i)
    (f : ℕ) (hf : f < rounds V) (p : G.Walk x y) (hp : p.IsPath)
    (hx : G.Reachable Q.root x) (hpos : 0 < p.length) :
    GoodSplit p (Q.trySplit e ω i f x y) := by
  let l : Fin (rounds V) := ⟨f,hf⟩
  let j := Q.scaleAt (Q.ladder e l) i x y
  obtain ⟨hlo,hhi⟩ := Q.scale_correct hQ (Q.ladder e l) (ha _) i hi p hp hx hpos
  have hr : Q.Relevant i j p := ⟨hx,hp,hpos,hi,hlo,hhi⟩
  obtain ⟨t,ht,hm⟩ := hh (l,i,j,x,y)
  let S : Set (ℕ × Option G.edgeSet) := {z | z.2 ∈ middleEvent p}
  rw [trySplit,dite_eq_left hf]
  apply retry_spec _ S (GoodSplit p) (by simp [GoodSplit]) _ _ _ ⟨t,ht,hm p hr⟩
  rintro ⟨r,d⟩
  have he : Q.Accurate (Q.trial e l r) := ha _
  exact consider_spec hQ.acyclic p hp hpos _ (net_ok G) _
    (fun z v => Q.present_correct hQ _ he i hi (some z) x v hx)
    _ (Q.sides_at hQ _ he i hi p hp hx hpos j hlo hhi) d

theorem drive_correct (hQ : Q.Valid) (e : Q.Observations k) (ha : Q.Sound e)
    (ω : Q.Samples) (hh : Q.Covers k ω) (i : Q.Clock) (hi : Q.Ready i)
    (p : G.Walk x y) (hp : p.IsPath) (hx : G.Reachable Q.root x) :
    drive Q.P (Q.ask e i) (Q.trySplit e ω i) (rounds V) x y = scan Q.P p := by
  have hreach {a b} {w : G.Walk a b} (hw : w.IsSubwalk p) : G.Reachable Q.root a := by
    obtain ⟨l,_,_⟩ := hw
    exact hx.trans l.reachable
  apply drive_scan Q.P (Q.ask e i) (Q.trySplit e ω i) p (rounds V) _ _ _ le_rfl p
    p.isSubwalk_rfl
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hp.length_lt.le)
      (bisection_fuel (Fintype.card V))
  · intro f hf b a z w hw
    exact Q.ask_correct hQ e ha i hi f hf b w (Walk.isPath_of_isSubwalk hw hp) (hreach hw)
  · intro f hf a z w hw ht
    apply Q.trySplit_correct hQ e ha ω hh i hi f hf w (Walk.isPath_of_isSubwalk hw hp)
      (hreach hw)
    cases w with
    | nil => simp [ask] at ht
    | cons => simp

end PathPrinting.Forest.Search
