module

public import PathPrinting.ArborSeeds

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V A B : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}
  {p q r : ℕ}

/-- Every reply prefix pays for its own requests. One positive reading
can also pay for a later zero-debit reservation. A draw pays for itself. -/
def Credit : Micro b c a A → ℕ → ℕ → Prop
  | .stop _, p, q => q ≤ p
  | .ask i k, p, q =>
    1 ≤ p + 2*debit i + coin i ∧ ∀ x, Credit (k x) (p + 2*debit i + coin i - 1) q

namespace Credit
variable {t : Micro b c a A}

theorem relax (h : Credit t p q) {u v : ℕ} (hp : p ≤ u) (hq : v ≤ q) :
    Credit t u v := by
  induction t generalizing p u with
  | stop => exact hq.trans (le_trans h hp)
  | ask i k ih => exact ⟨by have := h.1; omega,fun x => ih x (h.2 x) (by omega)⟩

theorem bind {k : A → Micro b c a B} (h : Credit t p q)
    (hk : ∀ x, Credit (k x) q r) : Credit (t.bind k) p r := by
  induction t generalizing p with
  | stop x => exact (hk x).relax h le_rfl
  | ask i g ih => exact ⟨h.1,fun x => ih x (h.2 x)⟩

theorem post (h : Credit t p q) (f : A → B) : Credit (t.post f) p q :=
  h.bind fun _ => le_rfl

theorem issue {i : Op b c a} (hi : 1 ≤ debit i) : Credit (issue i) 0 1 :=
  ⟨by omega,fun _ => show 1 ≤ 0+2*debit i+coin i-1 by omega⟩

theorem reserve (w : ℕ) : Credit (Arbor.reserve w : Micro b c a Unit) 1 0 :=
  ⟨by omega,fun _ => Nat.zero_le _⟩

theorem ballot {t : Micro b c a Bool} (h : Credit t 0 1) {n : ℕ} (hn : 0 < n) :
    Credit (t.ballot n) 0 1 := by
  have go (k : ℕ) (x : Fin (n+1)) (hx : x.val+k ≤ n) (p : ℕ) (hp : 1 ≤ k+p) :
      Credit (Dialogue.ballot.go t n k x hx) p 1 := by
    induction k generalizing x p with
    | zero => exact show 1 ≤ p by omega
    | succ k ih =>
      rw [Dialogue.ballot.go]
      exact (h.relax (Nat.zero_le p) le_rfl).bind fun _ => ih _ _ _ (by omega)
  exact go _ _ _ 0 hn

theorem expand {Ω : Type} {s : Menu Ω} (t : Dialogue s A)
    (read : ∀ i, Micro b c a (s.Answer i)) (slack : ∀ i, s.Answer i → ℕ)
    (hr : ∀ i, Credit (read i) 0 1) :
    Credit (t.expand Arbor.reserve read slack) 0 0 := by
  induction t with
  | stop => exact le_rfl
  | ask i k ih =>
    rw [Dialogue.expand]
    exact (hr i).bind fun x => (reserve _).bind fun _ => ih x

theorem settled {Ω : Type} {s : Menu Ω} {i : s.Index} {k : s.Answer i → Dialogue s A}
    (read : ∀ i, Micro b c a (s.Answer i)) (price : A → ℕ)
    (hr : ∀ i, Credit (read i) 0 1) :
    Credit ((Dialogue.ask i k).settle Arbor.reserve read price 0) 0 0 := by
  have go (t : Dialogue s A) (u : ℕ) : Credit (t.settle Arbor.reserve read price u) 1 0 := by
    induction t generalizing u with
    | stop x => exact (reserve _).post _
    | ask j next ih =>
      rw [Dialogue.settle]
      exact ((hr j).relax (by decide : 0 ≤ 1) le_rfl).bind fun x => ih x _
  rw [Dialogue.settle]
  exact (hr i).bind fun x => go (k x) _

/-- One extra credit covers a final reservation on a rejected request,
even when the balance has already reached zero. -/
theorem trim (h : Credit t p q) (m : ℕ) : Credit (Arbor.trim t m) (p+1) 0 := by
  induction t generalizing p m with
  | stop => exact Nat.zero_le _
  | ask i k ih =>
    rw [Arbor.trim]
    split
    · refine ⟨by omega,fun x => ?_⟩
      exact (ih x (h.2 x) _).relax (by have := h.1; omega) le_rfl
    · exact ⟨by omega,fun _ => Nat.zero_le _⟩

end Credit
end PathPrinting.Forest.Arbor
