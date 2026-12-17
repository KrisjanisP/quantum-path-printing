module

public import PathPrinting.Search
public import PathPrinting.SlotWiring

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots Forest
open scoped GraphFlow

/-- The value of `atPort x y` is irrelevant on nonedges. `ask` is
the padded classical function used by the coherent slot oracle. -/
structure Ports {V : Type} (G : SimpleGraph V) (p : ℕ) where
  atPort : V → V → Fin (2^p)
  ask : V → Fin (2^p) → Option (V × Fin (2^p))
  spec : ∀ x i y j, ask x i = some (y,j) ↔
    G.Adj x y ∧ i = atPort x y ∧ j = atPort y x

variable {V A E D : Type} {p q : ℕ} {G F : SimpleGraph V}

theorem Ports.reverse (P : Ports G p) {x y : V} {i j : Fin (2^p)}
    (h : P.ask x i = some (y,j)) : P.ask y j = some (x,i) := by
  obtain ⟨ha,rfl,rfl⟩ := (P.spec _ _ _ _).mp h
  exact (P.spec _ _ _ _).mpr ⟨ha.symm,rfl,rfl⟩

theorem Ports.unique (P : Ports G p) {x y z : V}
    (hy : G.Adj x y) (hz : G.Adj x z) (he : P.atPort x y = P.atPort x z) : y = z := by
  have h := (P.spec x (P.atPort x y) y (P.atPort y x)).mpr ⟨hy,rfl,rfl⟩
  rw [(P.spec x (P.atPort x y) z (P.atPort z x)).mpr ⟨hz,he,rfl⟩] at h
  exact congrArg Prod.fst (Option.some.inj h.symm)

def source : A ⊕ E × Bool ↪ Idx A E D where
  toFun := Sum.map id Sum.inl
  inj' := by
    rintro (a|a) (b|b) h <;> simp_all

def ends (N : Flow.Net V E) (i : E × Bool) :=
  (Layout.endpoint N i,Layout.endpoint N (i.1,!i.2))

theorem ends_eq (N : Flow.Net V F.edgeSet) (h : GraphFlow.IsOrientation F N)
    (i : F.edgeSet × Bool) : s((ends N i).1,(ends N i).2) = i.1.val := by
  rcases i with ⟨e,b⟩
  cases b
  · exact (Sym2.eq_swap ..).trans (h e)
  · exact h e

theorem ends_adj (N : Flow.Net V F.edgeSet) (h : GraphFlow.IsOrientation F N)
    (i : F.edgeSet × Bool) : F.Adj (ends N i).1 (ends N i).2 := by
  rw [← SimpleGraph.mem_edgeSet,ends_eq N h i]
  exact i.1.property

theorem ends_injective (N : Flow.Net V F.edgeSet) (h : GraphFlow.IsOrientation F N) :
    Function.Injective (ends N) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ he
  have hef : e = f := Subtype.ext (by
    have hs := ends_eq N h (e,b)
    rw [he,ends_eq N h (f,c)] at hs
    exact hs.symm)
  subst f
  have hn : N.tail e ≠ N.head e := (ends_adj N h (e,true)).ne
  cases b <;> cases c <;> simp_all [ends,Layout.endpoint,hn.symm]

def Ports.dest (P : Ports G p) (q : ℕ) (pin : A → V) (N : Flow.Net V E) :
    A ⊕ E × Bool → V × Loc p q
  | .inl a => (pin a,.inr 0)
  | .inr i => ((ends N i).1,.inl (P.atPort (ends N i).1 (ends N i).2))

theorem Ports.dest_injective (P : Ports G p) (q : ℕ) (pin : A → V)
    (hi : Function.Injective pin) (N : Flow.Net V F.edgeSet)
    (h : GraphFlow.IsOrientation F N) (hg : F ≤ G) :
    Function.Injective (P.dest q pin N) := by
  rintro (a|i) (b|j) he
  · exact congrArg Sum.inl (hi (congrArg Prod.fst he))
  · simp [dest] at he
  · simp [dest] at he
  · simp only [dest,Prod.mk.injEq,Sum.inl.injEq] at he
    have ha := hg (ends_adj N h i)
    have hb := he.2
    rw [he.1] at ha hb
    exact congrArg Sum.inr (ends_injective N h (Prod.ext he.1
      (P.unique ha (hg (ends_adj N h j)) hb)))

end PathPrinting.Physical
