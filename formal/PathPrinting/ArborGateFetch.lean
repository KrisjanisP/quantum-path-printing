module

public import PathPrinting.ArborGatePacket
public import PathPrinting.ArborGateLoader
public import PathPrinting.ArborGateScreen
public import PathPrinting.ArborGateCosts
public import PathPrinting.ArborTurnCost

@[expose] public section
namespace PathPrinting.Physical.LocalBit.Harness
open Forest Ingress

set_option synthInstance.maxSize 65536

variable {N a n p r l k : ℕ} {M Z A T : Type} [DecidableEq M]
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z}
  {L : Leads P C} (H : Harness L M) (hu : 0 < Nat.clog 2 N)
  (f : CutFields N (a+5) k) (s : Fin n) (q : ℕ)
local notation "u" => Nat.clog 2 N
local notation "d" => (u+1+(p+q))
local notation "rails" => Rack M (GuardRail N a) u p q d r l
local notation "bank" => rack u p q d r l H.bank (guardBank N a)

def prepareDeck : Deck rails l :=
  Deck.bits (packetCode M _ h s p q r l) ++ H.loadDeck _ s q ++ Deck.bits (H.analysisCode hu f q)

theorem prepare_script :
    Deck.script bank (H.prepareDeck hu f s q) = L.prepare (Screen.guard hu f) s q := by
  rw [prepareDeck,Deck.append,Deck.append,packet_script,H.load_script,H.analysis_script]
  rfl

/-- Every gate uses the same fixed rack in both enable sectors. The
reverse part undoes the entire preparation, including all raw calls. -/
def fetchDeck : Deck rails l :=
  let t := H.prepareDeck hu f s q
  t ++ Deck.bits (H.delivery a q) ++ List.reverse t

theorem fetch_implements :
    Implements (L.fetch (Screen.guard hu f) s q) (Deck.script bank (H.fetchDeck hu f s q)) := by
  simp only [fetchDeck,Deck.append,Deck.reverse,H.prepare_script]
  let t := L.prepare (Screen.guard hu f) s q
  exact ((Implements.refl t).append (H.delivery_implements hu f)).append (Implements.refl t.inverse)

theorem fetch_size :
    (Deck.script bank (H.fetchDeck hu f s q)).count = 2*(l+1) ∧
      List.length (H.fetchDeck hu f s q) = (L.fetch (Screen.guard hu f) s q).length + 2*d+2 := by
  refine ⟨(H.fetch_implements hu f s q).bill.1.trans (L.fetch_size _ s q).1,?_⟩
  have hr := congrArg List.length (H.prepare_script hu f s q)
  rw [Deck.length] at hr
  simp only [fetchDeck,List.length_append,Deck.bits,List.length_map,H.delivery_length,
    List.length_reverse,Leads.fetch,Script.length_inverse,(stamp_size _ _ _ _).2,hr]
  omega

end PathPrinting.Physical.LocalBit.Harness
