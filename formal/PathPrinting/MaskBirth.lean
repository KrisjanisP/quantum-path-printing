module

public import PathPrinting.TreeLaunch

@[expose] public section

namespace PathPrinting.Blocks.Thin

open Kruskal

variable {Ω I : Type*}

/-- First true mask index, or the word length if every mask is false. -/
def birth (b : Ω → I → Bool) : {k : ℕ} → (Fin k → Ω) → I → ℕ
  | 0, _, _ => 0
  | _k + 1, w, i => if b (w 0) i then 0 else birth b (Fin.tail w) i + 1

theorem birth_le (b : Ω → I → Bool) {k : ℕ} (w : Fin k → Ω) (i : I) :
    birth b w i ≤ k := by
  induction k with
  | zero => simp [birth]
  | succ k ih =>
    cases h : b (w 0) i with
    | false => simpa [birth, h] using Nat.succ_le_succ (ih (Fin.tail w))
    | true => simp [birth, h]

theorem birth_end (b : Ω → I → Bool) {k : ℕ} (w : Fin k → Ω) (i : I) :
    birth b w i = k ↔ ∀ j, b (w j) i = false := by
  induction k with
  | zero => exact ⟨fun _ j => j.elim0, fun _ => rfl⟩
  | succ k ih =>
    rw [birth, Fin.forall_fin_succ]
    change (if b (w 0) i then 0 else birth b (Fin.tail w) i + 1) = k + 1 ↔
      b (w 0) i = false ∧ ∀ j, b (Fin.tail w j) i = false
    cases b (w 0) i <;> simp [ih]

private theorem birth_cast (b : Ω → I → Bool) {k l : ℕ} (h : k = l)
    (w : Fin l → Ω) (i : I) : birth b (w ∘ Fin.cast h) i = birth b w i := by
  subst h
  rfl

theorem birth_append (b : Ω → I → Bool) {k l : ℕ} (w : Fin k → Ω)
    (v : Fin l → Ω) (i : I) :
    birth b (Fin.append w v) i =
      if birth b w i < k then birth b w i else k + birth b v i := by
  induction k with
  | zero => rw [Fin.append_left_nil w v rfl, birth_cast]; simp
  | succ k ih =>
    have happ : Fin.append w v =
        Fin.cons (w 0) (Fin.append (Fin.tail w) v) ∘
          Fin.cast (Nat.add_right_comm k 1 l) := by
      calc
        Fin.append w v = Fin.append (Fin.cons (w 0) (Fin.tail w)) v :=
          congrArg (fun u => Fin.append u v) (Fin.cons_self_tail w).symm
        _ = _ := Fin.append_cons _ _ _
    rw [happ, birth_cast]
    simp only [birth, Fin.cons_zero, Fin.tail_cons]
    by_cases h : b (w 0) i = true
    · simp [h]
    · simp only [ite_eq_right h]
      rw [ih (Fin.tail w)]
      by_cases ht : birth b (Fin.tail w) i < k
      · rw [ite_eq_left ht, ite_eq_left (Nat.succ_lt_succ ht)]
      · rw [ite_eq_right ht, ite_eq_right (by omega)]
        omega

variable {n : ℕ}

/-- Encode first true times followed by the two sorted endpoint fields. -/
def deck (b : Ω → Sym2 (Fin n) → Bool) (r d : ℕ) {k : ℕ}
    (w : Fin k → Ω) : Deck (Fin n) where
  key := code d (fun i => Fin.ofNat (2 ^ r) (birth b w i))
  limit := k * 2 ^ d * 2 ^ d

theorem deck_fits [NeZero n] (b : Ω → Sym2 (Fin n) → Bool) {r d k : ℕ} (w : Fin k → Ω)
    (hn : n ≤ 2 ^ d) (D : SimpleGraph (Fin n)) :
    Fits D (deck b r d w).key (r + d + d) (unpack n d) :=
  code_fits hn D _

theorem deck_prefix (b : Ω → Sym2 (Fin n) → Bool) {r d k : ℕ} (w : Fin k → Ω)
    (hk : k < 2 ^ r) (hn : n ≤ 2 ^ d) (i : Sym2 (Fin n)) :
    (deck b r d w).key i < (deck b r d w).limit ↔ birth b w i < k := by
  have hi := (birth_le b w i).trans_lt hk
  simpa only [deck, Fin.val_ofNat, Nat.mod_eq_of_lt hi] using
    (code_prefix hn (fun j => Fin.ofNat (2 ^ r) (birth b w j)) i k)

theorem deck_extends (b : Ω → Sym2 (Fin n) → Bool) {r d k l : ℕ} (w : Fin k → Ω)
    (v : Fin l → Ω) (hkl : k + l < 2 ^ r) (hn : n ≤ 2 ^ d) :
    Extends (deck b r d w) (deck b r d (Fin.append w v)) := by
  have hk : k < 2 ^ r := (Nat.le_add_right k l).trans_lt hkl
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right k l))
  · intro i hi
    have ht := (deck_prefix b w hk hn i).mp hi
    have he := (birth_append b w v i).trans (ite_eq_left ht)
    simp only [deck, Kruskal.code, he]
  · intro i hi
    have ht : ¬ birth b w i < k := fun h =>
      (Nat.not_lt_of_ge hi) ((deck_prefix b w hk hn i).mpr h)
    have he := (birth_append b w v i).trans (ite_eq_right ht)
    have ha := (birth_le b (Fin.append w v) i).trans_lt hkl
    have hp : (deck b r d (Fin.append w v)).key i < (deck b r d w).limit ↔
        birth b (Fin.append w v) i < k := by
      simpa only [deck, Fin.val_ofNat, Nat.mod_eq_of_lt ha] using
        (code_prefix hn (fun j => Fin.ofNat (2 ^ r) (birth b (Fin.append w v) j)) i k)
    exact Nat.le_of_not_gt fun h => (Nat.not_lt_of_ge (Nat.le_add_right _ _)) (he ▸ hp.mp h)

end PathPrinting.Blocks.Thin
