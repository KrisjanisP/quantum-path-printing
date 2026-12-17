module

public import PathPrinting.SharedPool
public import PathPrinting.OverloadLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open scoped Classical
open Recipe

theorem overload_shared {I : Type} [DecidableEq I] {P : Pricing} {B N : ℕ}
    {ask : I → Paid (ℕ × ℕ)} (h : ∀ i, Shared P (ask i) B N)
    (b : ℕ) (l : List I) :
    Shared P ((overloadedCall ask b l).send Prod.fst) B
      (2^l.length * (1 + l.length*(N*B))) := by
  induction l with
  | nil =>
      simpa [overloadedCall, Paid.send_ret] using Shared.ret P (∅ : Finset I) B
  | cons j l ih =>
      obtain ⟨t,W,hl,hc,hw⟩ := h j
      have ih' := ih.send (insert j)
      obtain ⟨s,U,sl,sc,sw⟩ := ih
      obtain ⟨s',U',sl',sc',sw'⟩ := ih'
      let f : (ℕ × ℕ) → Recipe P (Finset I) :=
        fun a => if b < a.1 then s' else s
      have hmain : Shared P ((ask j).seq (fun a =>
          if b < a.1 then ((overloadedCall ask b l).send Prod.fst).send (insert j)
          else (overloadedCall ask b l).send Prod.fst)) B
          (N*B + 2 * (2^l.length * (1 + l.length*(N*B)))) := by
        refine ⟨t.follow f, splicePool W f B ∪ (U ∪ U'), ?_, ?_, ?_⟩
        · rw [law_follow, hl]
          congr 1
          funext a
          by_cases ha : b < a.1 <;> simp [f, ha, sl, sl']
        · calc
            _ ≤ (splicePool W f B).card + (U ∪ U').card := Finset.card_union_le _ _
            _ ≤ W.card * B + (U.card + U'.card) :=
              Nat.add_le_add (splicePool_card W f B) (Finset.card_union_le _ _)
            _ ≤ N*B + 2 * (2^l.length * (1 + l.length*(N*B))) := by
              have := Nat.mul_le_mul_right B hc
              omega
        · intro m hm
          apply (hw m hm).splice hm
          intro a _ c hc'
          by_cases ha : b < a.1
          · simpa [f, ha] using (sw' c hc').mono (Finset.subset_union_right : U' ⊆ U ∪ U')
          · simpa [f, ha] using (sw c hc').mono (Finset.subset_union_left : U ⊆ U ∪ U')
      have heq : ((overloadedCall ask b (j :: l)).send Prod.fst) =
          (ask j).seq (fun a =>
            if b < a.1 then ((overloadedCall ask b l).send Prod.fst).send (insert j)
            else (overloadedCall ask b l).send Prod.fst) := by
        simp only [overloadedCall, Paid.send_seq, Paid.send_send]
        congr 1
        funext a
        by_cases ha : b < a.1 <;> simp [ha]
      rw [heq]
      apply hmain.mono
      simp only [List.length_cons, pow_succ, Nat.succ_mul]
      have hp : 1 ≤ 2^l.length := Nat.one_le_pow _ _ (by omega)
      have hp' := Nat.mul_le_mul_right (N*B) hp
      nlinarith [hp']

end PathPrinting.Forest
