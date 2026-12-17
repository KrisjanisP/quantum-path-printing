module

public import PathPrinting.IndexTable

@[expose] public section
namespace PathPrinting.Physical
open Slots

theorem busPin_owners {n u : ℕ} {I : Type} [Fintype I] (h : n ≤ 2^u) (p q : ℕ)
    (pin : I → Fin n) (pins : Fin 2 → Option (Fin n))
    (hp : ∀ v, (∃ i : Fin 2, pins i = some v) ↔ ∃ i : I, pin i = v) :
    busPin h p q pins = pinTest pin (bus (indexLabel h) p q) := by
  classical
  funext x
  unfold busPin
  rw [parseBus_eq]
  unfold Adapter.parse pinTest
  by_cases hx : ∃ a, bus (indexLabel h) p q a = x
  · obtain ⟨⟨v,j⟩,rfl⟩ := hx
    rw [(bus (indexLabel h) p q).injective.extend_apply,
      (bus (indexLabel h) p q).injective.extend_apply]
    cases j with
    | inl j => simp [isPin]
    | inr j =>
      change decide (j = 0 ∧ ∃ i : Fin 2, pins i = some v) = isPin pin (v,.inr j)
      unfold isPin
      apply decide_eq_decide.mpr
      simp only [Prod.mk.injEq,Sum.inr.injEq]
      constructor
      · rintro ⟨hj,hv⟩
        obtain ⟨i,hi⟩ := (hp v).mp hv
        exact ⟨i,hi.symm,hj⟩
      · rintro ⟨i,hv,hj⟩
        exact ⟨hj,(hp v).mpr ⟨i,hv.symm⟩⟩
  · rw [Function.extend_apply' _ _ _ hx,Function.extend_apply' _ _ _ hx]

/-- Pin addresses use auxiliary slot zero. -/
def pinWords {V I : Type} {u : ℕ} (label : V ↪ Word u) (p q : ℕ)
    (pin : I → V) (hi : Function.Injective pin) : I ↪ Word (u+1+(p+q)) where
  toFun i := bus label p q (pin i,.inr 0)
  inj' := by
    intro i j h
    exact hi (congrArg Prod.fst ((bus label p q).injective h))

theorem wired_pins {V I E D : Type} {u p q : ℕ} {L : Layout V I E D}
    (e : Wiring L p q) (label : V ↪ Word u) (hi : Function.Injective L.pin)
    (hp : ∀ i, e.index (.inl i) = (L.pin i,.inr 0)) :
    Function.Embedding.inl.trans (e.address (bus label p q)) =
      pinWords label p q L.pin hi := by
  apply Function.Embedding.ext
  intro i
  change bus label p q (e.index (.inl i)) = bus label p q (L.pin i,.inr 0)
  rw [hp i]

/-- Place two prescribed entries, then embed the rest within the capacity. -/
theorem place_two {I : Type} [Fintype I] {d : ℕ}
    (h : Fintype.card I ≤ Fintype.card (Word d)) (f : Bool ↪ I) (g : Bool ↪ Word d) :
    ∃ e : I ↪ Word d, f.trans e = g := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let s := Equiv.swap (e (f false)) (g false)
  let t := Equiv.swap (s (e (f true))) (g true)
  have hs : s (e (f false)) = g false := Equiv.swap_apply_left _ _
  have hn : g false ≠ s (e (f true)) := by
    rw [← hs]
    exact s.injective.ne (e.injective.ne (f.injective.ne Bool.false_ne_true))
  have hg : g false ≠ g true := g.injective.ne Bool.false_ne_true
  refine ⟨e.trans (s.trans t).toEmbedding,Function.Embedding.ext ?_⟩
  intro b
  change t (s (e (f b))) = g b
  cases b
  · rw [hs]
    exact Equiv.swap_apply_of_ne_of_ne hn hg
  · exact Equiv.swap_apply_left _ _

end PathPrinting.Physical
