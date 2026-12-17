module

public import PathPrinting.DirectionPool
public import PathPrinting.DirectionQueries
public import PathPrinting.ScanBits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Hash Direction
open scoped Classical
variable {V A I : Type} [Fintype V] {G : SimpleGraph V} {Q : Search G}
  {r L u n m : ℕ} {δ : ℝ}

theorem ScanWindow.label_width (h : Q.ScanWindow δ r L u) :
    Q.confirmSize r ≤ 2^(100*u) ∧ Q.codeSize r L ≤ 2^(100*u) := by
  let z := 2^u
  have hz : 1048576 ≤ z := by
    simpa [z] using Nat.pow_le_pow_right (show 0 < 2 by decide) h.large
  have hz' : 2 ≤ z := by omega
  have huz : u ≤ z := Nat.le_of_lt (Nat.lt_two_pow_self (n := u))
  have one : Room z 1 0 := ⟨hz',by simp⟩
  have two : Room z 2 1 := ⟨hz',by simpa⟩
  have hr : Room z (2^r) 10 := by
    refine ⟨hz',?_⟩
    unfold z
    rw [← pow_mul,Nat.mul_comm u]
    exact Nat.pow_le_pow_right (by decide) h.rank
  have hs : Room z L 4 := by
    refine ⟨hz',h.positions.trans ?_⟩
    rw [show 4 = 2+2 by decide,pow_add]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left huz _)
  have hc : Room z (Q.K+1) 2 := ⟨hz',by have := h.clocks; nlinarith⟩
  have ho : Room z (Fintype.card (Option Q.Clock)) 3 := by
    rw [Fintype.card_option]
    change Room z (Fintype.card (Fin (Q.K+1)) + 1) 3
    rw [Fintype.card_fin]
    exact hc.add one
  have ranks : Room z (Fintype.card (RankReply r)) 11 := by
    change Room z (Fintype.card (Option (Fin (2^r)))) 11
    rw [Fintype.card_option,Fintype.card_fin]
    exact hr.add one
  have basic := ((two.mul hc).add one).add (ho.mul ((two.mul hr).add one))
  have confirm := basic.add (ranks.mul one)
  have check := basic.add (ranks.mul confirm)
  have pos := basic.add (ranks.mul check)
  have code := one.add (hs.mul (pos.add hr))
  exact ⟨(confirm.relax (e := 100) (by decide)).bits,(code.relax (e := 100) (by decide)).bits⟩

private theorem label_stores (T : I → LabelTask V r) (t : Q.RScan r n I A)
    (ht : ∀ F, FitsSize F t (2^(100*u))) (hu : 20 ≤ u) (hm : m < 2^(400*u)) :
    ((Q.labelPlan T t).trim m).Stores (2^(910*u)) := by
  let F : ∀ i, Finset ((Q.labelMenu I r n).Answer i) :=
    fun _ => Finset.univ.image (@meanOf n)
  have hf (i : (Q.labelMenu I r n).Index) (x : (Q.labelMenu I r n).Answer i)
      (hx : x ∈ (Q.labelDraw T n i).support) : x ∈ F i := by
    change x ∈ ((bitsLaw (Q.labelMean T i) (Q.label_range T i) n).map meanOf).support at hx
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    change meanOf y ∈ Finset.univ.image (@meanOf n)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ((ht F).paying_stores (Q.labelDraw T n) (Q.labelAllowed T n) hf m
    (Q.labelSlack r n I)).mono (timedSize_bits hu hm)

theorem ScanWindow.lookup (h : Q.ScanWindow δ r L u) (hm : m < 2^(400*u))
    (f : V ↪ Bits r) (τ : Fin L → Seed r) (b : Code r L) :
    (Q.directRead δ f τ b).LocalPlan (Q.readCall δ f τ b) m (910*u) := by
  apply Recipe.localPlan_of (Q.directRead_law _ _ _ _)
  apply label_stores _ _ _ h.large hm
  exact fun F => (Q.lookup_size _ _ F).mono h.label_width.1

theorem ScanWindow.encode (h : Q.ScanWindow δ r L u) (hm : m < 2^(400*u))
    (f : V ↪ Bits r) (τ : Fin L → Seed r) (x y : V) (U D : ℕ) :
    (Q.directCode δ f τ x y U D).LocalPlan (Q.codeCall δ f τ x y U D) m (910*u) := by
  apply Recipe.localPlan_of (Q.directCode_law _ _ _ _ _ _ _)
  apply label_stores _ _ _ h.large hm
  exact fun F => (Q.codeScan_size _ _ _ F _).mono h.label_width.2

end PathPrinting.Forest.Search
