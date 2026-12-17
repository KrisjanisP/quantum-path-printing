module

public import PathPrinting.BranchPack
public import PathPrinting.BranchHistory
public import PathPrinting.GramMove

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)
    {t T : ℕ}

def oracle (T : ℕ) (a : A) : Bank (Shelf B T) H →ₗᵢ[ℂ] Bank (Shelf B T) H :=
  controlled fun d => p.action (p.record d.2).1 a

/-- The oracle is fixed across all rounds and controls. The value in a
history sector determines which answer isometry acts, including padding. -/
theorem oracle_pack (h : t ≤ T) (o : I → A) (v : Log B t → Bank I H) :
    (fun i => p.oracle T (o i) (pack (store h) v i)) = (pack (store h) (p.probe o v)).ofLp := by
  funext i
  apply controlled_pack
  intro l
  rfl

variable [FiniteDimensional ℂ H]

/-- Extend the transition on the occupied history sector to a single
isometry of the entire register, independently of all input replies. -/
theorem common (h : t < T) :
    ∃ U : Joint I (Shelf B T) H →ₗᵢ[ℂ] Joint I (Shelf B T) H,
      ∀ v : Log B t → Bank I H, U (pack (store h.le) v) =
        pack (store (Nat.succ_le_of_lt h)) (p.expand v) := by
  apply gram_move
  intro v u
  rw [pack_inner,pack_inner,p.expand_inner]

def step (T t : ℕ) : Joint I (Shelf B T) H →ₗᵢ[ℂ] Joint I (Shelf B T) H :=
  if h : t < T then Classical.choose (p.common h) else LinearIsometry.id

theorem step_pack (h : t < T) (v : Log B t → Bank I H) :
    p.step T t (pack (store h.le) v) = pack (store (Nat.succ_le_of_lt h)) (p.expand v) := by
  rw [step,dite_eq_left h]
  exact Classical.choose_spec (p.common h) v

end PathPrinting.Deferred.Press
