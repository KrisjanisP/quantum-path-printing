module

public import PathPrinting.TriadGates

@[expose] public section
namespace PathPrinting.Blocks.Triad

def zeroPrefix (k e : ℕ) : (m : ℕ) → m ≤ e → Circuit k e
  | 0, _ => [.start]
  | m+1, h => zeroPrefix k e m (Nat.le_of_succ_le h) ++ [.climb ⟨m,h⟩]

/-- Compute the zero-address flag, add the selected bit, and clear the line. -/
def zeroCircuit (k e : ℕ) (v : B) : Circuit k e :=
  let l := zeroPrefix k e e (le_refl e)
  l ++ [.finish v] ++ l.reverse

private def zeroLine {e : ℕ} (p : Addr e) (m : ℕ) : Line e :=
  fun i => if i.val ≤ m then (if p.val % 2^i.val = 0 then 1 else 0) else 0

private theorem zeroBit (n m : ℕ) :
    (if n.testBit m then 0 else (if n % 2^m = 0 then 1 else 0) : B) =
      (if n % 2^(m+1) = 0 then 1 else 0) := by
  have hd : n / 2^m % 2 < 2 := Nat.mod_lt _ (by decide)
  have hz : n % (2^m * 2) = 0 ↔ n % 2^m = 0 ∧ n / 2^m % 2 = 0 := by
    rw [Nat.mod_mul, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ]
  by_cases h : n / 2^m % 2 = 1
  · simp [h, hz]
  · simp [hz, show n / 2^m % 2 = 0 by omega]

private theorem zeroPrefix_run {k e : ℕ} (p : Addr e) (t : B) (m : ℕ) (h : m ≤ e) :
    run (zeroPrefix k e m h) p (0,0,0,t) = (0,0,zeroLine p m,t) := by
  induction m with
  | zero =>
    change (0,0,Function.update (0 : Line e) 0 (0+1),t) = (0,0,zeroLine p 0,t)
    congr 3
    funext i
    by_cases hi : i = 0
    · subst i
      simp [zeroLine, Nat.mod_one]
    · have hpos : ¬ i.val ≤ 0 := by
        intro hz
        apply hi
        apply Fin.ext
        simpa using hz
      simp [zeroLine, Function.update_of_ne hi, hpos]
  | succ m ih =>
    rw [zeroPrefix, append, ih]
    let a : Fin e := ⟨m,h⟩
    change (0,0,Function.update (zeroLine p m) a.succ
      (zeroLine p m a.succ + (if p.val.testBit a.val then 0 else zeroLine p m a.castSucc)),t)
      = (0,0,zeroLine p (m+1),t)
    congr 3
    funext i
    by_cases hi : i = a.succ
    · subst i
      simpa [zeroLine, a] using zeroBit (p.val) m
    · have hne : i.val ≠ m+1 := by
        intro hv
        exact hi (Fin.ext hv)
      have hle : i.val ≤ m+1 ↔ i.val ≤ m := by omega
      simp [Function.update_of_ne hi, zeroLine, hle]

theorem zero_run {k e : ℕ} (p : Addr e) (v t : B) :
    run (zeroCircuit k e v) p (0,0,0,t) = (0,0,0,t+(if p.val = 0 then v else 0)) := by
  rw [zeroCircuit, append, append, zeroPrefix_run]
  change run (zeroPrefix k e e (le_refl e)).reverse p
    (0,0,zeroLine p e,t+zeroLine p e (Fin.last e)*v) = _
  have hv : zeroLine p e (Fin.last e)*v = (if p.val = 0 then v else 0) := by
    by_cases h : p.val = 0 <;> simp [zeroLine, Nat.mod_eq_of_lt p.isLt, h]
  rw [hv, ← zeroPrefix_run p (t+(if p.val = 0 then v else 0)) e (le_refl e), undo]

private theorem zeroPrefix_length {k e m : ℕ} (h : m ≤ e) :
    (zeroPrefix k e m h).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [zeroPrefix, List.length_append, ih]; rfl

theorem zero_length (k e : ℕ) (v : B) : (zeroCircuit k e v).length = 2*(e+1)+1 := by
  simp only [zeroCircuit, List.length_append, List.length_reverse, zeroPrefix_length,
    List.length_singleton]
  omega

end PathPrinting.Blocks.Triad
