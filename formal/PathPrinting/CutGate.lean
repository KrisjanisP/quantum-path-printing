module

public import PathPrinting.NumberedRead
public import PathPrinting.ReversibleOrder

@[expose] public section
namespace PathPrinting.Electrical.CutGate
open Physical Ripple

def mismatch {b : ℕ} (a : Word b) (i : ℕ) (x c : Bool) : Bool :=
  (x ^^ (if h : i < b then a ⟨i,h⟩ else false)) || c

private theorem mismatch_prefix {b : ℕ} (a x : Word b) (i : ℕ) (hi : i ≤ b) :
    Ripple.value (mismatch a) (indexBits b x) i = false ↔
      ∀ j : Fin b, j.val < i → x j = a j := by
  induction i with
  | zero => simp [Ripple.value]
  | succ i ih =>
    have hk : i < b := hi
    let k : Fin b := ⟨i, hk⟩
    have hbit : (BitVec.ofFin (indexBits b x)).getLsbD i = x k := by
      rw [BitVec.getLsbD_ofFin]
      simpa only [Equiv.symm_apply_apply] using (indexBits_symm_testBit b (indexBits b x) k).symm
    have hxor : (x k ^^ a k) = false ↔ x k = a k := by
      rw [← Bool.xor_self (a k)]
      exact Bool.xor_left_inj
    rw [Ripple.value, mismatch, dite_eq_left hk, hbit, Bool.or_eq_false_iff, hxor, ih hk.le]
    constructor
    · rintro ⟨he, hp⟩ j hj
      by_cases hj' : j.val < i
      · exact hp j hj'
      · have : j = k := Fin.ext (by dsimp [k]; omega)
        simpa only [this] using he
    · intro h
      exact ⟨h k (Nat.lt_succ_self i), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩

theorem mismatch_run {b : ℕ} (a x : Word b) (t : Bool) :
    (Ripple.program b (mismatch a)).run (Ripple.blank (indexBits b x) (!t)) =
      Ripple.blank (indexBits b x) (t ^^ decide (x = a)) := by
  rw [Ripple.program_run]
  have hfalse : Ripple.value (mismatch a) (indexBits b x) b = false ↔ x = a := by
    rw [mismatch_prefix a x b le_rfl]
    exact ⟨fun h => funext (fun j => h j j.isLt), fun h j _ => congrFun h j⟩
  by_cases he : x = a
  · rw [hfalse.mpr he, decide_eq_true he]
    cases t <;> rfl
  · have hv : Ripple.value (mismatch a) (indexBits b x) b = true := by
      cases hc : Ripple.value (mismatch a) (indexBits b x) b
      · exact (he (hfalse.mp hc)).elim
      · rfl
    rw [hv, decide_eq_false he]
    cases t <;> rfl

theorem unchanged {b : ℕ} (g : Ripple.Gate b) (x : Ripple.Label b) :
    (g.act x).1 = x.1 := by
  rcases x with ⟨j, s, t⟩
  cases g <;> rfl

end PathPrinting.Electrical.CutGate
