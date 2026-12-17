module

public import PathPrinting.ArborGateFetch
public import PathPrinting.ArborGateCount
public import PathPrinting.ArborGateReset

@[expose] public section
namespace PathPrinting.Physical.LocalBit.Harness
open Forest Ingress

set_option synthInstance.maxSize 65536

variable {N a n p r l k d : ℕ} {M Z A T : Type} [DecidableEq M]
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z}
  {L : Leads P C} (H : Harness L M) (hu : 0 < Nat.clog 2 N)
  (f : CutFields N (a+5) k) (s : Fin n)
local notation "u" => Nat.clog 2 N

def readDeck : {d : ℕ} → (J : Panel n u p d) → Deck (Rack M (GuardRail N a) u p (cells J) d r l) l
  | _, .idle => []
  | _, .live q _ => H.fetchDeck hu f s q

def moveDeck : {d : ℕ} → (J : Panel n u p d) → Deck (Rack M (GuardRail N a) u p (cells J) d r l) l
  | _, .idle => []
  | _, .live q _ =>
    let b := H.fetchDeck hu f s q
    b ++ Deck.bits (shiftCode _ _ u p q _ r l) ++ b

variable (J : Panel n (Nat.clog 2 N) p d)

theorem read_implements : Implements (L.reader (Screen.guard hu f) s J).read
    (Deck.script (rack u p (cells J) d r l H.bank (guardBank N a)) (H.readDeck hu f s J)) := by
  cases J with
  | idle => exact Implements.refl []
  | live q b => exact H.fetch_implements hu f s q

theorem move_implements : Implements (L.reader (Screen.guard hu f) s J).move
    (Deck.script (rack u p (cells J) d r l H.bank (guardBank N a)) (H.moveDeck hu f s J)) := by
  cases J with
  | idle => exact Implements.refl []
  | live q b =>
    rw [moveDeck]
    erw [Deck.append,Deck.append]
    have ht := H.fetch_implements hu f s q
    exact (ht.append (shift_implements H.bank (guardBank N a))).append ht

theorem live_counts (q : ℕ) (b : Fin 2 → Option (Fin n)) :
    let j : Panel n u p (u+1+(p+q)) := .live q b
    (Deck.fee (H.readDeck hu f s j)).1 = 2*(l+1) ∧
      (Deck.fee (H.moveDeck hu f s j)).1 = 4*(l+1) := by
  intro j
  have hr := H.fetch_size hu f s q
  dsimp only [j,readDeck,moveDeck,cells]
  let e := rack u p q (u+1+(p+q)) r l H.bank (guardBank N a)
  rw [Deck.fee_calls e,Deck.fee_calls e,Deck.append,Deck.append,
    Script.count_append,Script.count_append,Deck.bits_count,hr.1]
  omega

end PathPrinting.Physical.LocalBit.Harness
