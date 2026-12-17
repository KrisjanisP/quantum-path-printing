module

public import PathPrinting.ArborGateMatch
public import PathPrinting.ArborGateDrop
public import PathPrinting.ArborGateShift

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest Ingress

set_option synthInstance.maxSize 65536

variable {p r l q : ℕ} {M Z : Type} [DecidableEq M]

section
variable {N a n k : ℕ} {A T : Type}
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z}
  {L : Leads P C} (H : Harness L M)
local notation "u" => Nat.clog 2 N
local notation "d" => (u+1+(p+q))

theorem Harness.delivery_implements (hu : 0 < u) (f : CutFields N (a+5) k) :
    Implements (stamp (Selector.Label u p) r l (bitSource C (Screen.guard hu f) q))
      (Deck.script (rack u p q d r l H.bank (guardBank N a)) (Deck.bits (H.delivery a q))) := by
  refine ⟨H.delivery_eval hu f,?_⟩
  rw [Script.Expands,Deck.bits_count,(stamp_size _ _ _ _).1,(stamp_size _ _ _ _).2,
    Deck.length,Deck.bits,List.length_map,H.delivery_length]
  omega

end

theorem shift_implements {u d : ℕ} {R G : Type} [DecidableEq G] (e : Z ≃ Bits M)
    (f : R ≃ Bits G) :
    Implements (exchangeScript _ d r l)
      (Deck.script (rack u p q d r l e f) (Deck.bits (shiftCode M G u p q d r l))) := by
  refine ⟨shift_eval e f,?_⟩
  rw [Script.Expands,Deck.bits_count,exchangeScript_count,exchangeScript_length,
    Deck.length,Deck.bits,List.length_map,shift_length]
  omega

end PathPrinting.Physical.LocalBit
