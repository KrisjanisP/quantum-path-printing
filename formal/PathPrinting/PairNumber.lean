module

public import PathPrinting.Cuts

@[expose] public section
namespace PathPrinting.Forest

/-- Encode an unordered pair by placing its smaller label in the low digits. -/
def pairNumber {V : Type} {u : ℕ} (f : V ↪ Fin (2^u)) (r : ℕ)
    (h : 2*u ≤ r) : Sym2 V ↪ Fin (2^r) where
  toFun := Sym2.lift ⟨fun x y =>
    ⟨min (f x).val (f y).val + 2^u * max (f x).val (f y).val, by
      have hx := (f x).isLt
      have hy := (f y).isLt
      have hm : min (f x).val (f y).val < 2^u := lt_of_le_of_lt (min_le_left _ _) hx
      have hM : max (f x).val (f y).val < 2^u := max_lt hx hy
      have hp : 0 < 2^u := by positivity
      have hb : 2^u * 2^u ≤ 2^r := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right (by decide) h
      nlinarith⟩, by
        intro x y
        apply Fin.ext
        simp only [min_comm, max_comm]⟩
  inj' := by
    intro a b
    refine Sym2.inductionOn₂ a b (fun x y z w hab => ?_)
    have hv := congrArg Fin.val hab
    change min (f x).val (f y).val + 2^u * max (f x).val (f y).val =
      min (f z).val (f w).val + 2^u * max (f z).val (f w).val at hv
    have hp : 0 < 2^u := by positivity
    have hl : min (f x).val (f y).val = min (f z).val (f w).val := by
      have hh := congrArg (fun n : ℕ => n % (2^u)) hv
      simpa [Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
        (lt_of_le_of_lt (min_le_left _ _) (f _).isLt)] using hh
    have hr : max (f x).val (f y).val = max (f z).val (f w).val := by
      have hh := congrArg (fun n : ℕ => n / (2^u)) hv
      simpa [Nat.mul_comm, Nat.add_mul_div_left, hp, Nat.div_eq_of_lt
        (lt_of_le_of_lt (min_le_left _ _) (f _).isLt)] using hh
    apply Sym2.eq_iff.mpr
    have hinj : ∀ a b, (f a).val = (f b).val → a = b :=
      fun a b hh => f.injective (Fin.ext hh)
    by_cases hxy : (f x).val ≤ (f y).val <;>
      by_cases hzw : (f z).val ≤ (f w).val
    · left
      simp only [min_eq_left hxy, max_eq_right hxy, min_eq_left hzw,
        max_eq_right hzw] at hl hr
      exact ⟨hinj _ _ hl, hinj _ _ hr⟩
    · right
      simp only [min_eq_left hxy, max_eq_right hxy,
        min_eq_right (le_of_not_ge hzw), max_eq_left (le_of_not_ge hzw)] at hl hr
      exact ⟨hinj _ _ hl, hinj _ _ hr⟩
    · right
      simp only [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy),
        min_eq_left hzw, max_eq_right hzw] at hl hr
      exact ⟨hinj _ _ hr, hinj _ _ hl⟩
    · left
      simp only [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy),
        min_eq_right (le_of_not_ge hzw), max_eq_left (le_of_not_ge hzw)] at hl hr
      exact ⟨hinj _ _ hr, hinj _ _ hl⟩

theorem pairNumber_val {V : Type} {u : ℕ} (f : V ↪ Fin (2^u)) (r : ℕ)
    (h : 2*u ≤ r) (x y : V) :
    (pairNumber f r h s(x,y)).val =
      min (f x).val (f y).val + 2^u * max (f x).val (f y).val := rfl

end PathPrinting.Forest
