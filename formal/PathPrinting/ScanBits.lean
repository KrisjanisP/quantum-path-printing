module

public import PathPrinting.ScanWidth
public import PathPrinting.SingleQueries
public import PathPrinting.StatePool
public import PathPrinting.PowerBits

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Recipe
variable {P : Pricing} {A : Type}

theorem Stores.mono {t : Recipe P A} {N M : ℕ} (h : t.Stores N) (hm : N ≤ M) :
    t.Stores M := by
  obtain ⟨W,hw,ht⟩ := h
  exact ⟨W,hw.trans hm,ht⟩

/-- Fixed-input, between-request state count. The transition table is
not part of the encoding, and the bound does not price its evaluation. -/
def LocalPlan (t : Recipe P A) (p : Paid A) (m d : ℕ) :=
  (t.trim m).Within m ∧ (t.trim m).law = p.timeout m ∧ (t.trim m).Stores (2^d)

theorem localPlan_of {t : Recipe P A} {p : Paid A} {m d : ℕ} (he : t.law = p)
    (hs : (t.trim m).Stores (2^d)) : t.LocalPlan p m d :=
  ⟨t.trim_within m,by rw [trim_law,he],hs⟩
end Recipe

namespace Forest
open Dialogue

set_option exponentiation.threshold 512 in
theorem timedSize_bits {u m : ℕ} (hu : 20 ≤ u) (hm : m < 2^(400*u)) :
    timedSize (2^(100*u)) m ≤ 2^(910*u) := by
  let z := 2^u
  have hz : 2 ≤ z := le_trans (show 2 ≤ u by omega)
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := u)))
  have one : Room z 1 0 := ⟨hz,by simp⟩
  have two : Room z 2 1 := ⟨hz,by simpa⟩
  have a : Room z (2^(100*u)) 100 := ⟨hz,by rw [Nat.mul_comm, pow_mul]⟩
  have b : Room z m 400 := by
    rw [Nat.mul_comm,pow_mul] at hm
    exact ⟨hz,hm.le⟩
  have w := ((one.add a).add (a.mul (b.add one))).mul (b.add two)
  exact (w.relax (e := 910) (by decide)).bits

namespace Search
open scoped GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

/-- One numeric window for the three local routines. No correctness
assumption on the forest, the stored state, or the sampled replies. -/
structure ScanWindow (δ : ℝ) (r L u : ℕ) : Prop where
  large : 20 ≤ u
  vertices : Fintype.card V ≤ 2^u
  levels : Q.b ≤ 20*u
  clocks : Q.K ≤ 30*u
  splits : rounds V ≤ 14*u
  draws : Q.freshDraws δ ≤ 10000*u^2
  trials : Q.scanTrials δ ≤ sampleBound u
  rank : r ≤ 10*u
  positions : L ≤ 10^8*u^2

variable {Q} {u m r L : ℕ} {δ : ℝ}

theorem ScanWindow.first [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)] (h : Q.ScanWindow δ r L u)
    (hm : m < 2^(400*u)) (x y : V) :
    (Q.directFirst (Q.scanTrials δ) (Q.freshDraws δ) x y).LocalPlan
      (Q.firstCall δ x y) m (910*u) := by
  have hh := Q.scan_width h.large h.vertices h.trials h.draws h.levels h.clocks h.splits x y
  have ht := hh.direct_stores (Q.drawLaw _ _) (Q.draw_allowed _ _) (Q.alphabet_mem _ _) m
    (Q.answerPrice (Q.scanTrials δ) (Q.freshDraws δ))
  exact Recipe.localPlan_of (Q.directFirst_law δ x y) (ht.mono (timedSize_bits h.large hm))

end Search

open CutPlan

theorem device_window {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (T a : ℕ) (hT : T ≤ 8*Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (D : Meter (scheme p T (a+3)) (Direction.width (Fintype.card V))
      (SeedWalk.trials (Direction.confidence (Fintype.card V) (a+3))))
    (hδ : D.δ = 1/(Fintype.card V:ℝ)^(a+128))
    (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) :
    let n := Fintype.card V
    (D.device i K x P).ScanWindow D.δ (Direction.width n)
      (SeedWalk.trials (Direction.confidence n (a+3))) (Nat.clog 2 n) := by
  intro n
  let u := Nat.clog 2 n
  let A := D.device i K x P
  let Q := scheme p T (a+3)
  have hu : 20 ≤ u := by unfold u n; omega
  obtain ⟨_,_,hl,_,hd,_,_,hH⟩ := scheme_window p T a hT ha
  have hb : A.b ≤ 20*u := hH (min i Q.m)
  have hc : A.K ≤ 30*u := by
    refine (componentIndex_le (Fintype.card V) A.b (∑ v, D.c v)).trans ?_
    change 5 + A.b + u ≤ _
    omega
  have hr : Direction.width n ≤ 10*u := le_rfl
  obtain ⟨hk,hs,_⟩ := A.repetitions hn ha hr hl hb hc hd
  rw [hδ]
  exact ⟨hu,Nat.le_pow_clog (by decide) n,hb,hc,hd,hk,hs,hr,hl⟩

end Forest
end PathPrinting
