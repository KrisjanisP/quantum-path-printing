module

public import PathPrinting.Paid
public import PathPrinting.ScanBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

def countCall {V : Type} (ask : V → V → Paid (Option (V × V))) (y : V) :
    ℕ → V → Paid (ℕ × ℕ)
  | 0, _ => Paid.ret (0,0)
  | n+1, x => Paid.seq (ask x y) fun a =>
      match a with
      | none => Paid.ret (0,1)
      | some (_,v) => Paid.send (countCall ask y n v) (fun a => (a.1+1,a.2+1))

theorem countCall_good {V : Type} {ask : V → V → Paid (Option (V × V))}
    {next : Next V} {y : V} {t δ : ℝ} (hd : 0 ≤ δ) (I : V → Prop)
    (hask : ∀ x, I x → Paid.Meets (ask x y) (· = next x y) t δ)
    (hnext : ∀ x u v, I x → next x y = some (u,v) → I v)
    (n : ℕ) {x : V} (hx : I x) :
    Paid.Meets (countCall ask y n x) (· = meteredCount next y n x)
      ((meteredCount next y n x).2 * t) (n * δ) := by
  induction n generalizing x with
  | zero =>
      simpa [countCall, meteredCount] using
        (Paid.ret_meets (P := fun a : ℕ × ℕ => a = (0,0)) rfl (t := 0) (δ := 0) le_rfl le_rfl)
  | succ n ih =>
      cases hn : next x y with
      | none =>
          have hh : Paid.Meets (countCall ask y (n+1) x)
              (· = (0,1)) (t+0) (δ+0) := by
            apply Paid.Meets.seq (hask x hx) le_rfl
            intro a ha
            rw [hn] at ha
            subst a
            exact Paid.ret_meets rfl le_rfl le_rfl
          simpa [countCall, meteredCount, hn] using
            hh.weaken (fun _ h => h) le_rfl (by nlinarith [mul_nonneg (Nat.cast_nonneg n) hd])
      | some e =>
          rcases e with ⟨u,v⟩
          have hv := hnext x u v hx hn
          have hh : Paid.Meets (countCall ask y (n+1) x)
              (· = ((meteredCount next y n v).1+1,(meteredCount next y n v).2+1))
              (t + (meteredCount next y n v).2 * t) (δ + n * δ) := by
            apply Paid.Meets.seq (hask x hx) (mul_nonneg (Nat.cast_nonneg n) hd)
            intro a ha
            rw [hn] at ha
            subst a
            exact (ih hv).send (fun a ha => by simp [ha])
          simpa [meteredCount, hn, Nat.cast_add, add_mul, add_comm] using hh

theorem countCall_cap {V : Type} {ask : V → V → Paid (Option (V × V))}
    {M : ℕ} (h : ∀ x y, Paid.Bound (ask x y) M)
    (y : V) (n : ℕ) (x : V) : Paid.Bound (countCall ask y n x) (n*M) := by
  induction n generalizing x with
  | zero => simpa [countCall] using Paid.ret_bound (0,0) 0
  | succ n ih =>
      have hh : Paid.Bound (countCall ask y (n+1) x) (M + n*M) := by
        apply Paid.Bound.seq (h x y)
        intro a
        cases a with
        | none => exact Paid.ret_bound _ _
        | some e =>
            rcases e with ⟨u,v⟩
            exact (ih v).send _
      simpa [Nat.succ_mul, Nat.add_comm] using hh

end PathPrinting.Forest
