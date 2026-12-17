module

public import PathPrinting.SplicePool

@[expose] public section
noncomputable section
namespace PathPrinting

open scoped Classical
open Recipe

/-- A single recipe before the deadline is set. One pool suffices for
all residuals of the trimmed recipe, for every starting budget below B.
The output type itself need not have finite cardinality. -/
def Shared (P : Pricing) {A : Type} (p : Paid A) (B N : ℕ) :=
  ∃ (t : Recipe P A) (W : Finset (Recipe P (Option A))),
    t.law = p ∧ W.card ≤ N ∧ ∀ m, m < B → (t.trim m).Covered W

namespace Shared
variable {P : Pricing} {X Y I : Type} {p : Paid X} {B N K : ℕ}

theorem mono (h : Shared P p B N) (hn : N ≤ K) : Shared P p B K := by
  obtain ⟨t,W,hl,hc,hw⟩ := h
  exact ⟨t,W,hl,hc.trans hn,hw⟩

theorem ret (P : Pricing) (x : X) (B : ℕ) : Shared P (Paid.ret x) B 1 :=
  ⟨.stop x,{.stop (some x)},rfl,by simp,fun _ _ => Finset.mem_singleton_self _⟩

theorem send (h : Shared P p B N) (g : X → Y) : Shared P (p.send g) B N := by
  obtain ⟨t,W,hl,hc,hw⟩ := h
  refine ⟨t.rename g,W.image (Recipe.rename (Option.map g)),by rw [rename_law,hl],
    Finset.card_image_le.trans hc,fun m hm => ?_⟩
  rw [rename_trim]
  exact (hw m hm).rename _

theorem union_bound {α β : Type*} (S : Finset α) (f : α → Finset β)
    [DecidableEq β] (h : ∀ i ∈ S, (f i).card ≤ K) :
    (S.biUnion f).card ≤ S.card * K := by
  calc
    _ ≤ ∑ i ∈ S, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, K := Finset.sum_le_sum h
    _ = _ := by simp

theorem family [Fintype I] {g : I → Paid X} (h : ∀ i, Shared P (g i) B N) :
    ∃ (t : I → Recipe P X) (W : Finset (Recipe P (Option X))),
      (∀ i, (t i).law = g i) ∧ W.card ≤ Fintype.card I * N ∧
      ∀ i m, m < B → ((t i).trim m).Covered W := by
  unfold Shared at h
  choose t W hl hc hw using h
  refine ⟨t,Finset.univ.biUnion W,hl,?_,fun i m hm => (hw i m hm).mono ?_⟩
  · simpa only [Finset.card_univ] using union_bound Finset.univ W (fun i _ => hc i)
  · exact fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem budgets {t : Recipe P X} (hl : t.law = p)
    (h : ∀ m, m < B → (t.trim m).Stores N) : Shared P p B (B*N) := by
  have h' : ∀ i : Fin B, ∃ U : Finset (Recipe P (Option X)),
      U.card ≤ N ∧ (t.trim i.val).Covered U := fun i => h i i.isLt
  choose U hc hw using h'
  refine ⟨t,Finset.univ.biUnion U,hl,?_,fun m hm => (hw ⟨m,hm⟩).mono ?_⟩
  · simpa using union_bound Finset.univ U (fun i _ => hc i)
  · exact fun _ hx => Finset.mem_biUnion.mpr ⟨⟨m,hm⟩,Finset.mem_univ _,hx⟩

/-- Only terminals in W can lead to a continuation. A natural-valued
reply on a branch of zero probability does not require a separate pool. -/
theorem seq (h : Shared P p B N) {g : X → Paid Y} (hg : ∀ x, Shared P (g x) B K) :
    Shared P (p.seq g) B (N*(B+K)) := by
  obtain ⟨t,W,hl,hc,hw⟩ := h
  unfold Shared at hg
  choose f U hf hu hU using hg
  let tails : Recipe P (Option X) → Finset (Recipe P (Option Y)) :=
    fun r => match r with
      | .stop (some x) => U x
      | _ => ∅
  have ht : (W.biUnion tails).card ≤ W.card * K := by
    apply union_bound
    intro r _
    unfold tails
    split
    · exact hu _
    · simp
  refine ⟨t.follow f,splicePool W f B ∪ W.biUnion tails,?_,?_,?_⟩
  · simp only [law_follow,hl,hf]
  · apply (Finset.card_union_le _ _).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add ((splicePool_card W f B).trans (Nat.mul_le_mul_right _ hc))
      (ht.trans (Nat.mul_le_mul_right _ hc))
  · intro m hm
    apply (hw m hm).splice hm
    intro x hx b hb
    exact (hU x b hb).mono fun _ hz => Finset.mem_biUnion.mpr ⟨_,hx,hz⟩

end Shared
end PathPrinting
