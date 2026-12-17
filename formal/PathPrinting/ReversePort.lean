module

public import PathPrinting.PortAssignment
public import PathPrinting.Prescribe
public import PathPrinting.SignedSwap

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped GraphFlow

variable {V A D : Type} {p q : ℕ} {G F : SimpleGraph V}
  {L : Slots.Layout V A F.edgeSet D} {P : Ports G p} {e : Wiring L p q}

def Ports.Fits (P : Ports G p) (e : Wiring L p q) :=
  ∀ i, e.index (source i) = P.dest q L.pin L.G i

/-- Edge legs keep their original numbered slots. Auxiliary pin offsets
can now distinguish two pin labels at the same vertex. -/
structure Ports.OffsetFits (P : Ports G p) (e : Wiring L p q)
    (offset : A → Fin (2^(p+q))) : Prop where
  pin : ∀ a, e.index (.inl a) = (L.pin a,.inr (offset a))
  leg : ∀ i : F.edgeSet × Bool, e.index (.inr (.inl i)) =
    ((ends L.G i).1,.inl (P.atPort (ends L.G i).1 (ends L.G i).2))

theorem Ports.wiring [Fintype V] [Fintype A] [Fintype D]
    (P : Ports G p) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (hi : Function.Injective L.pin)
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) :
    ∃ e : Wiring L p q, P.Fits e := by
  apply prescribe hv source ⟨_,P.dest_injective q L.pin hi L.G ho hg⟩
  · rintro (a|⟨f,b⟩)
    · rfl
    · cases b <;> rfl
  · rintro (a|⟨f,b⟩) <;> rfl

/-- Reject a slot if it is empty or the corresponding edge has
been filtered out. No subgraph degree or port renumbering is needed. -/
def Ports.route (P : Ports G p) (F : SimpleGraph V) (q : ℕ) :
    V × Loc p q → V × Loc p q := by
  classical
  exact fun z => match z.2 with
    | .inr _ => z
    | .inl i => match P.ask z.1 i with
      | none => z
      | some (y,j) => if F.Adj z.1 y then (y,.inl j) else z

def isPin (pin : A → V) (z : V × Loc p q) : Bool := by
  classical
  exact decide (∃ a, z = (pin a,.inr 0))

namespace Ports.Fits

theorem pin (h : P.Fits e) (a : A) : e.index (.inl a) = (L.pin a,.inr 0) :=
  h (.inl a)

theorem leg (h : P.Fits e) (i : F.edgeSet × Bool) :
    e.index (.inr (.inl i)) =
      ((ends L.G i).1,.inl (P.atPort (ends L.G i).1 (ends L.G i).2)) :=
  h (.inr i)

theorem mark (h : P.Fits e) (i : Idx A F.edgeSet D) :
    isPin L.pin (e.index i) = pinBit i := by
  classical
  unfold isPin
  cases i with
  | inl a => exact decide_eq_true ⟨a,h.pin a⟩
  | inr j =>
    apply decide_eq_false
    rintro ⟨a,ha⟩
    exact Sum.inr_ne_inl (e.index.injective (ha.trans (h.pin a).symm))

theorem zero_offset (h : P.Fits e) : P.OffsetFits e (fun _ => 0) := ⟨h.pin,h.leg⟩

end Ports.Fits

namespace Ports.OffsetFits
variable {offset : A → Fin (2^(p+q))}

theorem occupied (h : P.OffsetFits e offset) (ho : GraphFlow.IsOrientation F L.G)
    (x y : V) (ha : F.Adj x y) :
    ∃ i : F.edgeSet × Bool, e.index (.inr (.inl i)) = (x,.inl (P.atPort x y)) := by
  let f : F.edgeSet := ⟨s(x,y),ha⟩
  have he : s(L.G.tail f,L.G.head f) = s(x,y) := ho f
  rcases Sym2.eq_iff.mp he with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · refine ⟨(f,true),?_⟩
    rw [h.leg]
    simp [ends,Layout.endpoint,ht,hh]
  · refine ⟨(f,false),?_⟩
    rw [h.leg]
    simp [ends,Layout.endpoint,ht,hh]

theorem spare (h : P.OffsetFits e offset) (ho : GraphFlow.IsOrientation F L.G) (b : D) :
    P.route F q (e.index (.inr (.inr b))) = e.index (.inr (.inr b)) := by
  classical
  generalize he : e.index (.inr (.inr b)) = j
  rcases j with ⟨x,i|j⟩
  · simp only [Ports.route]
    cases ha : P.ask x i with
    | none => rfl
    | some a =>
      rcases a with ⟨y,j⟩
      by_cases hy : F.Adj x y
      · obtain ⟨i',hi'⟩ := h.occupied ho x y hy
        rw [((P.spec _ _ _ _).mp ha).2.1] at he
        have := e.index.injective (he.trans hi'.symm)
        exact (Sum.inr_ne_inl (Sum.inr.inj this)).elim
      · simp [hy]
  · rfl

theorem route (h : P.OffsetFits e offset) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (i : Idx A F.edgeSet D) :
    P.route F q (e.index i) = e.index (mate A F.edgeSet D i) := by
  classical
  rcases i with a | i | b
  · change _ = e.index (.inl a)
    rw [h.pin]
    rfl
  · have hs : ends L.G (i.1,!i.2) = (ends L.G i).swap := by
      rcases i with ⟨f,b⟩
      cases b <;> rfl
    have ha := ends_adj L.G ho i
    have he := (P.spec _ _ _ _).mpr ⟨hg ha,rfl,rfl⟩
    change _ = e.index (.inr (.inl (i.1,!i.2)))
    rw [h.leg,h.leg,hs]
    simp [Ports.route,he,ha]
  · exact h.spare ho b

end Ports.OffsetFits

namespace Ports.Fits

theorem occupied (h : P.Fits e) (ho : GraphFlow.IsOrientation F L.G)
    (x y : V) (ha : F.Adj x y) :
    ∃ i : F.edgeSet × Bool, e.index (.inr (.inl i)) = (x,.inl (P.atPort x y)) :=
  h.zero_offset.occupied ho x y ha

theorem spare (h : P.Fits e) (ho : GraphFlow.IsOrientation F L.G) (b : D) :
    P.route F q (e.index (.inr (.inr b))) = e.index (.inr (.inr b)) :=
  h.zero_offset.spare ho b

theorem route (h : P.Fits e) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (i : Idx A F.edgeSet D) :
    P.route F q (e.index i) = e.index (mate A F.edgeSet D i) :=
  h.zero_offset.route hg ho i

end Ports.Fits
end PathPrinting.Physical
