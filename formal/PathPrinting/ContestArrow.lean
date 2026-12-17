module

public import PathPrinting.PortAssignment

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

structure Arrow (V I : Type) where
  src : V
  slot : I
  dst : V

abbrev Fetch (V I : Type) := V → I → Option V

def Represents {V I : Type} (F : SimpleGraph V) (read : Fetch V I) :=
  ∀ u v, F.Adj u v ↔ ∃ i, read u i = some v

def filteredFetch {V I : Type} (read : Fetch V I) (keep : Sym2 V → Bool) : Fetch V I :=
  fun u i => (read u i).bind fun v => if keep s(u,v) then some v else none

theorem Represents.filter {V I : Type} {F G : SimpleGraph V} {read : Fetch V I}
    (h : Represents G read) (keep : Sym2 V → Bool)
    (hf : ∀ u v, F.Adj u v ↔ G.Adj u v ∧ keep s(u,v) = true) :
    Represents F (filteredFetch read keep) := by
  intro u v
  rw [hf, h]
  constructor
  · rintro ⟨⟨i, hi⟩, hk⟩
    exact ⟨i, by simp [filteredFetch, hi, hk]⟩
  · rintro ⟨i, hi⟩
    cases hr : read u i with
    | none => simp [filteredFetch, hr] at hi
    | some w =>
      simp only [filteredFetch, hr, Option.bind_some] at hi
      split at hi
      next hk =>
        have hw : w = v := Option.some.inj hi
        subst w
        exact ⟨⟨i, hr⟩, hk⟩
      next => contradiction

theorem Represents.delete {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {read : Fetch V I} (h : Represents G read) (g : Sym2 V) :
    Represents (G.deleteEdges {g}) (filteredFetch read (fun a => decide (a ≠ g))) := by
  apply h.filter
  intro u v
  simp

def slotFetch {V : Type} {G : SimpleGraph V} {p : ℕ} (P : Physical.Ports G p) :
    Fetch V (Fin (2^p)) := fun u i => (P.ask u i).map Prod.fst

theorem slotFetch_represents {V : Type} {G : SimpleGraph V} {p : ℕ}
    (P : Physical.Ports G p) : Represents G (slotFetch P) := by
  intro u v
  constructor
  · intro h
    refine ⟨P.atPort u v, ?_⟩
    simp [slotFetch, (P.spec _ _ _ _).mpr ⟨h, rfl, rfl⟩]
  · rintro ⟨i, hi⟩
    cases ha : P.ask u i with
    | none => simp [slotFetch, ha] at hi
    | some pair =>
      rcases pair with ⟨w, j⟩
      simp [slotFetch, ha] at hi
      subst w
      exact ((P.spec _ _ _ _).mp ha).1

def matrixFetch {V : Type} (test : V → V → Bool) : Fetch V V :=
  fun u v => if test u v then some v else none

theorem matrixFetch_represents {V : Type} {G : SimpleGraph V} (test : V → V → Bool)
    (h : ∀ u v, G.Adj u v ↔ test u v = true) : Represents G (matrixFetch test) := by
  intro u v
  rw [h]
  constructor
  · intro ht
    exact ⟨v, by simp [matrixFetch, ht]⟩
  · rintro ⟨i, hi⟩
    simp only [matrixFetch] at hi
    split at hi
    next ht =>
      have hv : i = v := Option.some.inj hi
      subst i
      exact ht
    next => contradiction

end PathPrinting.Electrical

