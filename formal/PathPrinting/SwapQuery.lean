module

public import PathPrinting.ReversibleBasis

@[expose] public section
namespace PathPrinting.Physical

abbrev Word (d : ℕ) := Fin d → Bool

def zero (d : ℕ) : Word d := fun _ => false

def xorWord {d : ℕ} (x y : Word d) := fun i => x i ^^ y i

def query {d : ℕ} (f : Word d → Word d) : Equiv.Perm (Word d × Word d) where
  toFun z := (z.1, xorWord z.2 (f z.1))
  invFun z := (z.1, xorWord z.2 (f z.1))
  left_inv z := by
    rcases z with ⟨x, y⟩
    change (x, xorWord (xorWord y (f x)) (f x)) = (x, y)
    apply Prod.ext
    · rfl
    · funext i
      change ((y i ^^ f x i) ^^ f x i) = y i
      cases y i <;> cases f x i <;> rfl
  right_inv z := by
    rcases z with ⟨x, y⟩
    change (x, xorWord (xorWord y (f x)) (f x)) = (x, y)
    apply Prod.ext
    · rfl
    · funext i
      change ((y i ^^ f x i) ^^ f x i) = y i
      cases y i <;> cases f x i <;> rfl

def exchange {d : ℕ} (f : Word d → Word d) : Equiv.Perm (Word d × Word d) :=
  (query f).trans ((Equiv.prodComm _ _).trans (query f))

def clean {I : Type} {d : ℕ} (e : I ↪ Word d) : I ↪ Word d × Word d where
  toFun i := (e i, zero d)
  inj' := by
    intro i j h
    exact e.injective (congrArg Prod.fst h)

theorem exchange_clean {I : Type} {d : ℕ} (e : I ↪ Word d)
    (f : Word d → Word d) (p : Equiv.Perm I)
    (hp : ∀ i, p (p i) = i) (hf : ∀ i, f (e i) = e (p i)) (i : I) :
    exchange f (clean e i) = clean e (p i) := by
  have hz (w : Word d) : xorWord (zero d) w = w := by
    funext j
    change (false ^^ w j) = w j
    cases w j <;> rfl
  change (xorWord (zero d) (f (e i)),
    xorWord (e i) (f (xorWord (zero d) (f (e i))))) = (e (p i), zero d)
  rw [hf i, hz, hf (p i), hp i]
  apply Prod.ext
  · rfl
  · funext j
    change (e i j ^^ e i j) = false
    cases e i j <;> rfl

theorem exchange_wave {I : Type} {d : ℕ} (e : I ↪ Word d)
    (f : Word d → Word d) (p : Equiv.Perm I)
    (hp : ∀ i, p (p i) = i) (hf : ∀ i, f (e i) = e (p i))
    (x : I → ℝ) :
    Ripple.permute (exchange f) (Ripple.inject (clean e) x) =
      Ripple.inject (clean e) (Ripple.permute p x) :=
  Ripple.permute_inject (clean e) (exchange f) p (exchange_clean e f p hp hf) x

end PathPrinting.Physical
