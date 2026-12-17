module

public import PathPrinting.IndexBus

@[expose] public section
namespace PathPrinting.Physical

def busPin {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (pins : Fin 2 → Option (Fin n)) (x : Word (u+1+(p+q))) : Bool :=
  match parseBus h p q x with
  | some (v, .inr j) => decide (j = 0 ∧ ∃ i : Fin 2, pins i = some v)
  | _ => false

theorem busPin_eq {n u : ℕ} {I : Type} [Fintype I] (h : n ≤ 2^u) (p q : ℕ)
    (pin : I → Fin n) (hi : Fintype.card I ≤ 2) :
    ∃ pins : Fin 2 → Option (Fin n),
      busPin h p q pins = pinTest pin (bus (indexLabel h) p q) := by
  classical
  let e : I ↪ Fin 2 := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hi)
  let pins : Fin 2 → Option (Fin n) := Function.extend e (fun i => some (pin i)) (fun _ => none)
  have hp (v : Fin n) : (∃ i : Fin 2, pins i = some v) ↔ ∃ i : I, pin i = v := by
    constructor
    · rintro ⟨i, hv⟩
      by_cases he : ∃ a, e a = i
      · obtain ⟨a, rfl⟩ := he
        exact ⟨a, Option.some.inj (by simpa [pins, e.injective.extend_apply] using hv)⟩
      · simp [pins, Function.extend_apply' _ _ _ he] at hv
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp [pins, e.injective.extend_apply]⟩
  refine ⟨pins, ?_⟩
  funext x
  unfold busPin
  rw [parseBus_eq]
  unfold Adapter.parse pinTest
  by_cases hx : ∃ a, bus (indexLabel h) p q a = x
  · obtain ⟨⟨v, j⟩, rfl⟩ := hx
    rw [(bus (indexLabel h) p q).injective.extend_apply,
      (bus (indexLabel h) p q).injective.extend_apply]
    cases j with
    | inl j => simp [isPin]
    | inr j =>
      change decide (j = 0 ∧ ∃ i : Fin 2, pins i = some v) =
        isPin pin (v, Sum.inr j)
      unfold isPin
      apply decide_eq_decide.mpr
      simp only [Prod.mk.injEq, Sum.inr.injEq]
      constructor
      · rintro ⟨hj, hv⟩
        obtain ⟨i, hi⟩ := (hp v).mp hv
        exact ⟨i, hi.symm, hj⟩
      · rintro ⟨i, hv, hj⟩
        exact ⟨hj, (hp v).mpr ⟨i, hv.symm⟩⟩
  · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]

theorem busPin_card {n u : ℕ} (h : n ≤ 2^u) :
    Fintype.card (Fin 2 → Option (Fin n)) ≤ 2^(2*(u+1)) := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  have hb : n + 1 ≤ 2^(u+1) := by
    rw [pow_succ]
    have : 0 < 2^u := pow_pos (by decide) _
    omega
  calc
    (n+1)^2 ≤ (2^(u+1))^2 := Nat.pow_le_pow_left hb _
    _ = 2^(2*(u+1)) := by rw [← pow_mul]; congr 1; omega

end PathPrinting.Physical
