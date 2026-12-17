module

public import PathPrinting.ArborCountTag

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Search SeedWalk

set_option autoImplicit false

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V)

/-- Take the tag seed at the requested position, observing before moving.
Only the tag packing and the tag half of the stored tape are read. -/
def stepTagTape (z : Symbol V a) (i : Fin (tags V a)) : Hash.Seed (names V) :=
  (b.g (visit (replay (command (Direction.side (Fintype.card V))) 1) z.2.1 z.2.2 i)).1

variable (c : V → ℕ) (u : Site V a)

theorem stepTagTape_eq : stepTagTape b u.z = tape b c u := rfl

/-- An out-of-range lookup index gives a blank target on the same pin. -/
def stepLookupFocus (b : Setup V) (_c : V → ℕ) (u : Site V a) (k : Label V a) :
    Unit → Limit V → Focus V a :=
  fun _ d =>
    if hk : k.index < 2^names V then
      ⟨.unchanged,u.x,(none,some (stepTagTape b u.z k.pos,k.exponent,d,some (⟨k.index,hk⟩,none)))⟩
    else ⟨.unchanged,u.x,(none,none)⟩

theorem stepLookupFocus_eq (k : Label V a) :
    stepLookupFocus b c u k =
      (fun i => focus b c u ((base b c u).lookupShape b.f (tape b c u) k i)) := by
  funext i d
  by_cases hk : k.index < 2^names V
  · simp only [stepLookupFocus,focus,lookupShape,TaskShape.skip,TaskShape.menu,
      dite_eq_left hk,TargetMenu.data]; rfl
  · simp only [stepLookupFocus,focus,lookupShape,TaskShape.skip,TaskShape.menu,
      dite_eq_right hk,TargetMenu.data]; rfl

/-- Only the first forward request skips the supplied pair and pins at
its far endpoint. The two bucket requests keep the original anchor. -/
def stepTagFocus (b : Setup V) (_c : V → ℕ) (u : Site V a) (x y : V)
    (j : Fin (names V+1)) : Search.TagId (names V) (tags V a) → Limit V → Focus V a
  | (i,.inl _), d =>
    ⟨.skip s(x,y),y,(none,some (stepTagTape b u.z i,j,d,none))⟩
  | (i,.inr (.inl k)), d =>
    ⟨.unchanged,u.x,(none,some (stepTagTape b u.z i,j,d,some (k,none)))⟩
  | (i,.inr (.inr (k,v))), d =>
    ⟨.unchanged,u.x,(none,some (stepTagTape b u.z i,j,d,some (k,some v)))⟩

theorem stepTagFocus_eq (x y : V) (j : Fin (names V+1)) :
    stepTagFocus b c u x y j =
      (fun i => focus b c u ((base b c u).forwardShape b.f x y (tape b c u) j i)) := by
  funext i d
  rcases i with ⟨i,_ | k | ⟨k,v⟩⟩
  · rfl
  · simp only [stepTagFocus,focus,forwardShape,TaskShape.skip,TaskShape.menu,
      dite_eq_left k.isLt,TargetMenu.data]; rfl
  · rfl

end PathPrinting.Forest.Arbor
