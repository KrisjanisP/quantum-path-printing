module

public import PathPrinting.ArborPairBill

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V : Type} [Fintype V] {b : Setup V} {c : V → ℕ} {a : ℕ}
  (S : Station b c a) (f : ∀ i : Op b c (a+2), PMF (Output i))

theorem Station.project {M N : Type} [AddMonoid M] [AddMonoid N]
    (fee : Op b c (a+2) → M) (opening : M) (g : M →+ N)
    (k : ℕ) (x : StreamState V a) (m : Balance V) :
    (S.replay f fee opening k x m).send (fun z => (z.1,g z.2)) =
      S.replay f (fun i => g (fee i)) (g opening) k x m := by
  rw [S.replay_eq,S.replay_eq,record_map]

variable {n : ℕ} {b : Setup (Fin n)} {c : Fin n → ℕ} (S : Station b c a)
  (f : ∀ i : Op b c (a+2), PMF (Output i))

theorem Station.couple (fee bill : Op b c (a+2) → Columns) (m : ℕ)
    (h : ∀ i, opOK i → Align m (fee i) (bill i))
    (k : ℕ) (x : StreamState (Fin n) a) (b₀ : Balance (Fin n)) :
    let start : Columns := ((((0,0,0,1),0),0),0)
    Coupled m (S.replay f fee start k x b₀) (S.replay f bill start k x b₀) := by
  intro start
  let pair := fun i => (fee i,bill i)
  refine ⟨S.replay f pair (start,start) k x b₀,?_,?_,?_⟩
  · exact S.project f pair (start,start) (AddMonoidHom.fst _ _) k x b₀
  · exact S.project f pair (start,start) (AddMonoidHom.snd _ _) k x b₀
  · intro y hy
    let P : Columns × Columns → Prop := fun z => Align m z.1 z.2
    have hz : P 0 := ⟨Physical.Reader.Within.zero,rfl,rfl,rfl,rfl⟩
    have ho : P (start,start) := ⟨Physical.Reader.Within.zero,rfl,rfl,rfl,rfl⟩
    rw [S.replay_eq] at hy
    exact record_closed _ _ _ _ _ _ P hz ho (fun _ _ h₁ h₂ => Align.add h₁ h₂) h _ _ _ y hy

end PathPrinting.Forest.Arbor
