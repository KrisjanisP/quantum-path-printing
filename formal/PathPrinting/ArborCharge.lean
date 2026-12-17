module

public import PathPrinting.ArborSplice
public import PathPrinting.ArborPriceSteps
public import PathPrinting.CallWidth

@[expose] public section
noncomputable section
open scoped Classical
namespace PathPrinting.Forest.Arbor
open Dialogue
open scoped GraphFlow

variable {V A : Type} [Fintype V] {b : Setup V} {c : V → ℕ} {a : ℕ}

def replies (b : Setup V) (c : V → ℕ) (a : ℕ) :
    ∀ i, Finset ((panel b c a).Answer i) := by
  intro i
  cases i <;> exact Finset.univ

theorem replies_full (b : Setup V) (c : V → ℕ) (a : ℕ) :
    Complete (q := panel b c a) (replies b c a) := by
  intro i x
  cases i <;> exact Finset.mem_univ _

abbrev Seats {V A : Type} [Fintype V] {b : Setup V} {c : V → ℕ} {a : ℕ}
    (t : Micro b c a A) (N : ℕ) := FitsSize (q := panel b c a) (replies b c a) t N

theorem single (i : Op b c a) [Fintype (Output i)] :
    Seats (issue i) (1 + Fintype.card (Output i)) := by
  have h : (replies b c a i).card ≤ Fintype.card (Output i) := Finset.card_le_univ _
  exact (FitsSize.ask (q := panel b c a) (F := replies b c a) (i := i)
    (k := Dialogue.stop) (fun x _ => FitsSize.stop _ x)).mono (by simpa)

theorem clipped {N : ℕ} {t : Micro b c a A} (h : Seats t N) (m : ℕ) :
    Seats (trim t m) (N*(m+1)*2) := by
  let D := fun (d : Micro b c a A) (s : Fin (m+1)) => trim d s.val
  have hcard : Fintype.card (Fin (m+1)) = m+1 := Fintype.card_fin _
  refine (h.substitute (uses_true _) D ?_ (Fin.last m)).mono (by rw [hcard])
  intro d _ s
  refine ⟨{D d s,.stop none},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro W hw
  have hm : D d s ∈ ({D d s,.stop none} : Finset (Micro b c a (Option A))) ∪ W :=
    Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  cases d with
  | stop x => exact hm
  | ask i k =>
    unfold D at hm ⊢
    rw [trim] at hm ⊢
    by_cases hi : debit i ≤ s.val
    · rw [ite_eq_left hi] at hm ⊢
      refine ⟨hm,fun x hx => ?_⟩
      exact (hw x hx (⟨s.val-debit i,by omega⟩ : Fin (m+1))).mono Finset.subset_union_right
    · rw [ite_eq_right hi] at hm ⊢
      exact ⟨hm,fun _ _ => Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem ballot_room {u n : ℕ} (hu : 20 ≤ u) (hn : n ≤ sampleBound u) :
    Room (2^u) n 5 ∧ Room (2^u) ((n+1)*(n+1)*(3+1)) 14 := by
  have hz : 1048576 ≤ 2^u := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  have h : Room (2^u) n 5 := by
    refine ⟨by omega,hn.trans ?_⟩
    rw [sampleBound,show 5 = 3+2 by decide,pow_add]
    exact Nat.mul_le_mul ((show 10^13 ≤ (1048576:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hz _))
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have t := h.add (show Room (2^u) 1 0 from ⟨by omega,by simp⟩)
  have four : Room (2^u) (3+1) 1 := ⟨by omega,by rw [pow_one]; omega⟩
  exact ⟨h,((t.mul t).mul four).relax (by decide)⟩

/-- Refining each empirical value to repeated single-bit measurements
retains its caller and one count pair. A debit follows the last reading. -/
theorem expand_bits {Ω : Type} {q : Menu Ω} {u n : ℕ} (hu : 20 ≤ u) (hn : n ≤ sampleBound u)
    (F : ∀ i, Finset (q.Answer i)) (t : Dialogue q A)
    (ht : FitsSize F t (2^(100*u))) (read : ∀ i, Micro b c a (q.Answer i))
    (hs : ∀ i, Cover (q := panel b c a) (replies b c a) (F i) (read i) ((n+1)*(n+1)*(3+1)))
    (hc : ∀ i, (F i).card ≤ n+1) (slack : ∀ i, q.Answer i → ℕ) :
    Seats (t.expand reserve read slack) (2^(120*u)) := by
  obtain ⟨h,k⟩ := ballot_room hu hn
  have one : Room (2^u) 1 0 := ⟨h.base,by simp⟩
  have R := (Room.full (by omega : 1 ≤ u) 100).mul ((k.add (h.add one)).add one)
  exact (ht.expanded (r := panel b c a) (fun w => .reserve w) read slack hs hc).mono
    (R.relax (e := 120) (by decide)).bits

theorem ballotOutputs_card (n : ℕ) : (ballotOutputs n).card ≤ n+1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

end PathPrinting.Forest.Arbor
