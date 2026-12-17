module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace PathPrinting.Forest

def descend (present : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo => if present (lo+2^k) then descend present k lo else descend present k (lo+2^k)

def memberLabel (present : ℕ → Bool) (r : ℕ) : Option ℕ :=
  if present (2^r) then some (descend present r 0) else none

def LabelResult {V : Type*} {r : ℕ} (label : V → Fin (2^r)) (P : V → Prop)
    (out : Option ℕ) : Prop :=
  (out = none ↔ ¬ ∃ v, P v) ∧
    ∀ j, out = some j → ∃ v, P v ∧ (label v).val = j ∧
      ∀ u, P u → j ≤ (label u).val

theorem member_correct {V : Type*} (r : ℕ) (label : V → Fin (2^r))
    (P : V → Prop) (present : ℕ → Bool)
    (h : ∀ i, i ≤ 2^r → (present i = true ↔ ∃ v, P v ∧ (label v).val < i)) :
    LabelResult label P (memberLabel present r) := by
  have hd : ∀ k lo, lo + 2^k ≤ 2^r →
      (∀ v, P v → lo ≤ (label v).val) → present (lo+2^k) = true →
      ∃ v, P v ∧ (label v).val = descend present k lo ∧
        ∀ u, P u → descend present k lo ≤ (label u).val := by
    intro k
    induction k with
    | zero =>
      intro lo hb hl hp
      obtain ⟨v, hv, hlt⟩ := (h (lo+2^0) hb).mp hp
      have he : (label v).val = lo := by simp at hlt; have := hl v hv; omega
      exact ⟨v, hv, by simpa [descend] using he, by simpa [descend] using hl⟩
    | succ k ih =>
      intro lo hb hl hp
      have hpw : 2^(k+1) = 2^k + 2^k := by simp [Nat.pow_succ, Nat.mul_succ]
      have hpow : 0 ≤ 2^k := Nat.zero_le _
      have hb' : lo + 2^k ≤ 2^r := by omega
      cases ht : present (lo+2^k) with
      | true =>
        simpa [descend, ht] using ih lo hb' hl ht
      | false =>
        have hl' : ∀ v, P v → lo+2^k ≤ (label v).val := by
          intro v hv
          by_contra hn
          have ht' := (h (lo+2^k) hb').mpr ⟨v, hv, by omega⟩
          simp [ht] at ht'
        have hb'' : (lo+2^k)+2^k ≤ 2^r := by omega
        have hp' : present ((lo+2^k)+2^k) = true := by simpa [hpw, Nat.add_assoc] using hp
        simpa [descend, ht] using ih (lo+2^k) hb'' hl' hp'
  unfold LabelResult memberLabel
  cases ht : present (2^r) with
  | false =>
    have he : ¬ ∃ v, P v := by
      intro ⟨v, hv⟩
      have := (h (2^r) (le_refl _)).mpr ⟨v, hv, (label v).isLt⟩
      simp [ht] at this
    simp [he]
  | true =>
    have he := hd r 0 (by simp) (by intro v hv; omega) (by simpa using ht)
    have hex : ∃ v, P v := by obtain ⟨v, hv, _⟩ := he; exact ⟨v, hv⟩
    simp only [↓reduceIte, Option.some_ne_none, false_iff, not_not]
    exact ⟨hex, by intro j hj; cases hj; exact he⟩

theorem member_local (r : ℕ) (present : ℕ → Bool) :
    ∃ s : Finset ℕ, s.card ≤ r+1 ∧ (∀ j ∈ s, j ≤ 2^r) ∧
      ∀ p : ℕ → Bool, (∀ j ∈ s, p j = present j) →
        memberLabel p r = memberLabel present r := by
  have hd : ∀ k lo, lo + 2^k ≤ 2^r →
      ∃ s : Finset ℕ, s.card ≤ k ∧ (∀ j ∈ s, j ≤ 2^r) ∧
        ∀ p : ℕ → Bool, (∀ j ∈ s, p j = present j) →
          descend p k lo = descend present k lo := by
    intro k
    induction k with
    | zero =>
      intro lo hb
      exact ⟨∅, by simp, by simp, by intro p hp; rfl⟩
    | succ k ih =>
      intro lo hb
      have hpw : 2^(k+1) = 2^k + 2^k := by simp [Nat.pow_succ, Nat.mul_succ]
      have hpow : 0 ≤ 2^k := Nat.zero_le _
      have hb' : lo + 2^k ≤ 2^r := by omega
      cases ht : present (lo+2^k) with
      | true =>
        obtain ⟨s, hs, hsbound, hseq⟩ := ih lo hb'
        refine ⟨insert (lo+2^k) s, ?_, ?_, ?_⟩
        · exact le_trans (Finset.card_insert_le _ _) (by omega)
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hb'
          · exact hsbound j hj
        · intro p hp
          have htest := hp (lo+2^k) (Finset.mem_insert_self _ _)
          have hrest := hseq p (by intro j hj; exact hp j (Finset.mem_insert_of_mem hj))
          simpa [descend, ht, htest] using hrest
      | false =>
        have hb'' : (lo+2^k)+2^k ≤ 2^r := by omega
        obtain ⟨s, hs, hsbound, hseq⟩ := ih (lo+2^k) hb''
        refine ⟨insert (lo+2^k) s, ?_, ?_, ?_⟩
        · exact le_trans (Finset.card_insert_le _ _) (by omega)
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hb'
          · exact hsbound j hj
        · intro p hp
          have htest := hp (lo+2^k) (Finset.mem_insert_self _ _)
          have hrest := hseq p (by intro j hj; exact hp j (Finset.mem_insert_of_mem hj))
          simpa [descend, ht, htest] using hrest
  obtain ⟨s, hs, hsbound, hseq⟩ := hd r 0 (by simp)
  refine ⟨insert (2^r) s, ?_, ?_, ?_⟩
  · exact le_trans (Finset.card_insert_le _ _) (by omega)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_refl _
    · exact hsbound j hj
  · intro p hp
    have htest := hp (2^r) (Finset.mem_insert_self _ _)
    have hrest := hseq p (by intro j hj; exact hp j (Finset.mem_insert_of_mem hj))
    simp [memberLabel, htest, hrest]

end PathPrinting.Forest
