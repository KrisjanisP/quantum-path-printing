module

public import PathPrinting.PortFetch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Physical Forest Slots

abbrev Contact (V I : Type) := (V × I) × (V × I)

namespace Contact
variable {V I J : Type} {D : SimpleGraph V}

/-- Use the reference orientation already used by the edge tests. The
proof that the returned pair is live supplies no slot data. -/
def align (D : SimpleGraph V) (z : Contact V I) (h : D.Adj z.1.1 z.2.1) :
    Stamped D I := by
  classical
  let e : D.edgeSet := ⟨s(z.1.1,z.2.1),h⟩
  exact (e,if (Search.net D).tail e = z.1.1 then (z.1.2,z.2.2) else (z.2.2,z.1.2))

def decode (D : SimpleGraph V) (o : Option (Contact V I))
    (h : ∀ z, o = some z → D.Adj z.1.1 z.2.1) : Option (Stamped D I) :=
  o.pmap (align D) h

theorem decode_congr {u v : Option (Contact V I)} (he : u = v)
    {hu : ∀ z, u = some z → D.Adj z.1.1 z.2.1}
    {hv : ∀ z, v = some z → D.Adj z.1.1 z.2.1} :
    decode D u hu = decode D v hv := by subst u; rfl

def frame (f : V → V → I) (x y : V) : Contact V I := ((x,f x y),(y,f y x))

theorem align_frame (f : V → V → I) (x y : V) (h : D.Adj x y) :
    align D (frame f x y) h = Stamped.tag f (D := D) ⟨s(x,y),h⟩ := by
  classical
  let e : D.edgeSet := ⟨s(x,y),h⟩
  have he : s((Search.net D).tail e,(Search.net D).head e) = s(x,y) := Search.net_ok D e
  change (e,if (Search.net D).tail e = x then (f x y,f y x) else (f y x,f x y)) =
    Stamped.tag f e
  rcases Sym2.eq_iff.mp he with ⟨ht,hh⟩|⟨ht,hh⟩
  · simp [ht,hh,Stamped.tag]
  · simp [ht,hh,Stamped.tag,h.ne.symm]

/-- Reference value of the two address registers before they are aligned.
This predicate is used to prove correctness of two different readers. -/
def expected (D : SimpleGraph V) (f : V → V → I) :
    Idx Bool D.edgeSet J → Option (Contact V I)
  | .inr (.inl z) =>
    let b := ends (Search.net D) z
    some (frame f b.1 b.2)
  | _ => none

theorem live (f : V → V → I) (i : Idx Bool D.edgeSet J) (z : Contact V I)
    (he : expected D f i = some z) : D.Adj z.1.1 z.2.1 := by
  rcases i with _|u|_ <;> try contradiction
  exact (Option.some.inj he) ▸ ends_adj (Search.net D) (Search.net_ok D) u

theorem decode_eq (f : V → V → I) (i : Idx Bool D.edgeSet J)
    {o : Option (Contact V I)} (he : o = expected D f i)
    (ho : ∀ z, o = some z → D.Adj z.1.1 z.2.1) :
    decode D o ho = (edgeTag _ _ _ i).map (Stamped.tag f) := by
  subst o
  rcases i with _|u|_
  · rfl
  · let t := ends (Search.net D) u
    have ht : D.Adj t.1 t.2 := ends_adj (Search.net D) (Search.net_ok D) u
    have he : (⟨s(t.1,t.2),ht⟩ : D.edgeSet) = u.1 :=
      Subtype.ext (ends_eq (Search.net D) (Search.net_ok D) u)
    change some (align D (frame f t.1 t.2) ht) = some (Stamped.tag f u.1)
    rw [align_frame,he]
  · rfl

end Contact
end PathPrinting.Electrical
