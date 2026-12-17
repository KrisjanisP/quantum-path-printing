module

public import PathPrinting.OracleWord
public import PathPrinting.Capacity
public import PathPrinting.ModelRates

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

open Forest
open scoped GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : ℕ}

theorem packed_exists (hp : ∀ v, ports G v ≤ D) :
    ∃ L : Lists G (Nat.clog 2 D), ∀ v i,
      (L.neighbor v i).isSome = true ↔ i.val < ports G v := by
  classical
  have hc (v : V) : Fintype.card { y // G.Adj v y } = ports G v := by
    rw [ports_eq_degree]
    exact SimpleGraph.card_neighborSet_eq_degree G v
  let e (v : V) : { y // G.Adj v y } ≃ Fin (ports G v) :=
    Fintype.equivOfCardEq (by simpa using hc v)
  have bound (v : V) : ports G v ≤ 2 ^ Nat.clog 2 D :=
    (hp v).trans (Nat.le_pow_clog (by decide) D)
  let L : Lists G (Nat.clog 2 D) :=
    { atPort := fun v y => if h : G.Adj v y then
        Fin.castLE (bound v) (e v ⟨y, h⟩) else 0
      neighbor := fun v i => if h : i.val < ports G v then
        some ((e v).symm ⟨i.val, h⟩).val else none
      spec := by
        intro v i y
        by_cases hi : i.val < ports G v
        · simp only [hi, ↓reduceDIte, Option.some.injEq]
          constructor
          · intro hy
            have ha : G.Adj v y := hy ▸ ((e v).symm ⟨i.val, hi⟩).property
            refine ⟨ha, ?_⟩
            simp only [ha, ↓reduceDIte]
            apply Fin.ext
            have hh : (⟨y, ha⟩ : { y // G.Adj v y }) = (e v).symm ⟨i.val, hi⟩ :=
              Subtype.ext hy.symm
            rw [hh, Equiv.apply_symm_apply]
            rfl
          · rintro ⟨ha, he⟩
            simp only [ha, ↓reduceDIte] at he
            have he' : (⟨i.val, hi⟩ : Fin (ports G v)) = e v ⟨y, ha⟩ := by
              apply Fin.ext
              simpa using congrArg (fun z : Fin (2 ^ Nat.clog 2 D) => z.val) he
            have := congrArg (fun z => ((e v).symm z).val) he'
            simpa using this
        · simp only [hi, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
          intro ha he
          simp only [ha, ↓reduceDIte] at he
          have hh := (e v ⟨y, ha⟩).isLt
          have := congrArg Fin.val he
          simp only [Fin.val_castLE] at this
          omega }
  refine ⟨L, ?_⟩
  intro v i
  simp [L]

theorem ports_exist (hp : ∀ v, ports G v ≤ D) :
    Nonempty (Ports G (Nat.clog 2 D)) := by
  obtain ⟨L, _⟩ := packed_exists hp
  exact ⟨L.ports⟩

def vertexId (V : Type) [Fintype V] :
    V ↪ Fin (2 ^ Nat.clog 2 (Fintype.card V)) := vertexNumber V

end PathPrinting.Physical
