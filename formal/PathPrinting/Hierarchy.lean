module

public import PathPrinting.CutConfidence
public import PathPrinting.Scheme
public import PathPrinting.Leaf
public import PathPrinting.Inside
public import PathPrinting.Chance

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk MeasureTheory
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- Simultaneous diameter and disabling guarantee with explicit randomness.
The conditional probability is for exact root survival. The supplied
scale estimate T may be any integer in the stated interval. -/
theorem hierarchy_for (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hl : p.length ≤ T) (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let Q := scheme p T a
    let u := halfSeed n
    let stride := spacing Q.N
    Q.Valid ∧ Q.h Q.m = 1 ∧ (∀ i, Q.h (i+1) = max 1 (Q.h i / Q.N)) ∧
      (∃ b ≤ (12 + 4800000*(10+2*(a+7))) * Nat.clog 2 n,
        Fintype.card (Coins u stride Q.L) = 2^b) ∧
      ∀ e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)),
        15/16 ≤ chance (Q.survive e stride) ∧
          chance (Q.survive e stride ∩ Q.breach e stride) / chance (Q.survive e stride)
            ≤ 1/(n:ℝ)^a := by
  let n := Fintype.card V
  let Q := scheme p T a
  let u := halfSeed n
  obtain ⟨hQ,hend,hstep⟩ := scheme_spec hG p hp T a hl hu hn
  refine ⟨hQ,hend,hstep,⟨_,scheme_bits p T a hn,word_card _ _ _⟩,?_⟩
  intro e
  have hL : 10 ≤ Q.L := Nat.le_add_right _ _
  obtain ⟨hj,_,hN⟩ := baseLog_spec n (by unfold n; omega)
  have htests : 2*Q.tests*n^a ≤ Q.N^Q.L := count_enough n _ a Q.m hj hN hQ.depth
  let _ : MeasurableSpace (Coins u (spacing Q.N) Q.L) := ⊤
  have : MeasurableSingletonClass (Coins u (spacing Q.N) Q.L) := ⟨fun _ => trivial⟩
  exact Q.confident e hQ hL a htests


theorem hierarchy (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hl : p.length ≤ T) (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let Q := scheme p T a
    let u := halfSeed n
    let stride := spacing Q.N
    Q.Valid ∧ Q.h Q.m = 1 ∧ (∀ i, Q.h (i+1) = max 1 (Q.h i / Q.N)) ∧
      (∃ b ≤ (12 + 4800000*(10+2*(a+7))) * Nat.clog 2 n,
        Fintype.card (Coins u stride Q.L) = 2^b) ∧
      ∃ e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)),
        15/16 ≤ chance (Q.survive e stride) ∧
          chance (Q.survive e stride ∩ Q.breach e stride) / chance (Q.survive e stride)
            ≤ 1/(n:ℝ)^a := by
  intro n Q u stride
  obtain ⟨hQ, hend, hstep, hcard, hall⟩ := hierarchy_for hG p hp T a hl hu hn
  have hbits : 3*Q.r-1 ≤ 2*u := by
    change 3*(4*Nat.clog 2 n)-1 ≤ 2*(6*Nat.clog 2 n)
    omega
  exact ⟨hQ, hend, hstep, hcard, pack hQ.bits hbits, hall _⟩

end PathPrinting.Forest
