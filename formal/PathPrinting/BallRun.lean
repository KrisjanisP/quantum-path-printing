module

public import PathPrinting.BallCost
public import PathPrinting.BallLeaves
public import PathPrinting.BallStack

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A : ℕ} {α M : ℝ} {c : V → ℕ} {P : Settings}

namespace Settings

def writer (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ) (α : ℝ) :=
  Stream.step (P.ask G c b A α) (P.heightCap (Fintype.card V))

def start (P : Settings) (s t : V) : Stream.Stack V :=
  [.write s,.call (P.heightCap (Fintype.card V)) s t]

def fuel (P : Settings) (b : ℕ) (α : ℝ) (N : ℕ) :=
  Stream.ticks (baseRadius b α) (P.heightCap N) + 2

theorem stream (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ) (α : ℝ)
    (s t : V) :
    (P.writer G c b A α).run (P.fuel b α (Fintype.card V)) (P.start s t) =
      (printPath (P.ask G c b A α) (P.heightCap (Fintype.card V)) s t).send
        (fun r => (true,r)) :=
  Stream.stream_eq (node_leafBound G b A α (P.serve G c b A) _) s t le_rfl

theorem stack (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (b A : ℕ) (α : ℝ)
    (s t : V) :
    let m := P.heightCap (Fintype.card V)
    let R := baseRadius b α
    Stream.Plan m R (P.start s t) ∧
      ∀ z, Stream.Plan m R z → z.length ≤ R+m+2 ∧
        ∀ v w i, (.inr (v,w),i) ∈ (P.writer G c b A α z).support → Stream.Plan m R w := by
  intro m R
  refine ⟨Stream.Plan.initial _ _ _ _,?_⟩
  intro z hz
  exact ⟨hz.length_le,fun _ _ _ hs => hz.advance (node_leafBound _ _ _ _ _ _) hs⟩

end Settings

theorem Promise.run (hw : Promise p b A α) (h : P.Ready b A α) (hc : Capacity G c)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M)
    (hcap : P.cap b α G s c p.length) (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    let N := Fintype.card V
    Meets ((P.writer G c b A α).run (P.fuel b α N) (P.start s t))
      (fun z => z.1 = true ∧ Shortest G s t z.2)
      (P.price b α N p.length M) ((P.heightCap N:ℝ)*(2*p.length*P.risk)) := by
  intro N
  rw [Settings.stream]
  exact (hw.price h hc hm hcap hL).send (fun _ hr => ⟨rfl,hr⟩)

end PathPrinting.Balls
