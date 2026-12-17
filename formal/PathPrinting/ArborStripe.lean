module

public import PathPrinting.ArborAlive
public import PathPrinting.ArborLocalMirror

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo

def weave (p q : ℕ) : Fin (2^q) × Fin (2^p) ≃ Fin (2^(p+q)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_add, Nat.mul_comm]))

theorem weave_pad (p q : ℕ) (j : Fin (2^p)) : weave p q (0,j) = pad q j := by
  apply Fin.ext
  change j.val + 2^p * (0 : Fin (2^q)).val = j.val
  simp

private theorem weave_lt (p q : ℕ) (a : Fin (2^q)) (j : Fin (2^p)) :
    (weave p q (a,j)).val < 2^p ↔ a = 0 := by
  change j.val + 2^p * a.val < 2^p ↔ a = 0
  constructor
  · intro h
    apply Fin.ext
    change a.val = 0
    by_contra hn
    have ha : 1 ≤ a.val := by omega
    have hm := Nat.mul_le_mul_left (2^p) ha
    rw [Nat.mul_one] at hm
    omega
  · rintro rfl
    simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using j.isLt

private theorem stripe_bit (p q : ℕ) (a : Fin (2^q)) (j : Fin (2^p)) :
    (below (p+q) (2^p)).bit (weave p q (a,j)) = decide (a = 0) := by
  have h : 2^p ≤ 2^(p+q) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [below_bit h, weave_lt]

def stripe (p q : ℕ) (b : Bool) (x : Fin (2^(p+q)) → ℝ)
    (i : Fin (2^(p+q))) : ℝ :=
  let k := (weave p q).symm i
  if b then Comparison.serialH p (fun j => x (weave p q (k.1,j))) k.2 else x i

theorem stripe_respects (p q : ℕ) :
    Test.Respects (below (p+q) (2^p)).bit (stripe p q) := by
  intro b i x y h
  obtain ⟨⟨a,j⟩,rfl⟩ := (weave p q).surjective i
  cases b with
  | false => simpa [stripe] using h _ rfl
  | true =>
    have hrow : (fun k => x (weave p q (a,k))) =
        (fun k => y (weave p q (a,k))) := by
      funext k
      exact h _ (by simp only [stripe_bit])
    simpa [stripe] using congrArg (fun z => Comparison.serialH p z j) hrow

theorem stripe_zero (p q : ℕ) (b : Bool) (i : Fin (2^(p+q))) :
    stripe p q b (fun _ => 0) i = 0 := by
  cases b <;> simp [stripe, Comparison.serialH_eq, Comparison.spread]

theorem stripe_eq (p q : ℕ) (x : Aisle p q → ℝ) (i : Fin (2^(p+q))) :
    stripe p q ((below (p+q) (2^p)).bit i) (fun j => x (false,j)) i =
      rotate p q x (false,i) := by
  obtain ⟨⟨a,j⟩,rfl⟩ := (weave p q).surjective i
  by_cases ha : a = 0
  · subst a
    simp only [rotate, stripe_bit, decide_true, stripe, Equiv.symm_apply_apply, ite_true]
    simp only [weave_pad, short_pad]
  · have hj : 2^p ≤ (weave p q (a,j)).val :=
      Nat.le_of_not_gt (fun h => ha ((weave_lt p q a j).mp h))
    rw [rotate_off x _ hj]
    simp [stripe, stripe_bit, ha]

end PathPrinting.Physical.Halo
