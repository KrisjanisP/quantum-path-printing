module

public import PathPrinting.PortAlign

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph Forest Slots

/-- The first field labels the layout. After measurement the reader
only has the address and the second field, the reciprocal oracle. -/
structure Socket {V : Type} (G : SimpleGraph V) (I : Type) where
  slot : V → V → I
  ask : V → I → Option (V × I)
  spec : ∀ x i y j, ask x i = some (y,j) ↔ G.Adj x y ∧ i = slot x y ∧ j = slot y x

namespace Socket
variable {V I J : Type} {G D : SimpleGraph V} {p : ℕ}

def ports (P : Ports G p) : Socket G (Fin (2^p)) := ⟨P.atPort,P.ask,P.spec⟩

def list (L : Lists G p) := ports L.ports

def matrix (test : V → V → Bool) (ht : ∀ x y, G.Adj x y ↔ test x y = true) :
    Socket G V where
  slot _ y := y
  ask x i := if test x i then some (i,x) else none
  spec := by
    intro x i y j
    by_cases h : i = y
    · subst i
      by_cases hy : test x y = true <;> simp [ht,hy,eq_comm]
    · simp [h]

variable (S : Socket G I)

/-- Finite basis labels, before erasing the direction. At this level
the end tags omit pins and spares. A wired reader must separately show
that these are rejected using just its physical measurement. -/
def address (D : SimpleGraph V) : Idx Bool D.edgeSet J → Option (V × I)
  | .inr (.inl z) =>
    let b := ends (Search.net D) z
    some (b.1,S.slot b.1 b.2)
  | _ => none

def fetch (a : Option (V × I)) : Option (Contact V I) :=
  a.bind fun z => (S.ask z.1 z.2).map (Prod.mk z)

theorem fetch_eq (hd : D ≤ G) (i : Idx Bool D.edgeSet J) :
    S.fetch (S.address D i) = Contact.expected D S.slot i := by
  rcases i with _|u|_
  · rfl
  · have hs := (S.spec _ _ _ _).mpr
      ⟨hd (ends_adj (Search.net D) (Search.net_ok D) u),rfl,rfl⟩
    simp only [fetch,address,Option.bind_some,hs,Option.map_some]
    rfl
  · rfl

theorem live (hd : D ≤ G) (i : Idx Bool D.edgeSet J) (z : Contact V I)
    (he : S.fetch (S.address D i) = some z) : D.Adj z.1.1 z.2.1 :=
  Contact.live S.slot i z ((S.fetch_eq hd i).symm.trans he)

def receive (hd : D ≤ G) (i : Idx Bool D.edgeSet J) : Option (Stamped D I) :=
  Contact.decode D (S.fetch (S.address D i)) (S.live hd i)

theorem receive_eq (hd : D ≤ G) (i : Idx Bool D.edgeSet J) :
    S.receive hd i = (edgeTag _ _ _ i).map (Stamped.tag S.slot) :=
  Contact.decode_eq _ i (S.fetch_eq hd i) _

end Socket
end PathPrinting.Electrical
