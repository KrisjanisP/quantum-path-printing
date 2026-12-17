module

public import PathPrinting.ArborGateTurn

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.LocalBit.Harness
open Forest Ingress Halo
open scoped Classical

variable {N a n p r l k d : ℕ} {M Z A T : Type} [DecidableEq M]
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z}
  {L : Leads P C} (H : Harness L M) (hu : 0 < Nat.clog 2 N)
  (f : CutFields N (a+5) k) (s : Fin n) (t : TagFields N)
  (J : Panel n (Nat.clog 2 N) p d) (W : Word (Nat.clog 2 N+p) → Word r)
local notation "u" => Nat.clog 2 N
local notation "bank" => rack u p (cells J) d r l H.bank (guardBank N a)
local notation "plug" => Socket Z (Screen.Store N a) u p (cells J)
local notation "raw" => (fun y : plug => Selector.raw W (Prod.fst y))
local notation "F" => Screen.guard hu f

/-- Count bit and sign gates from the generated lists. The two sweeps
are billed separately and the two Hadamard ribbons go in the rotation ledger. -/
def bitPulse : Reader.Pulse d r l :=
  (Deck.fee (H.moveDeck hu f s J) + (0,shellPrice h t p r l J),fun on x =>
    let z := H.turn hu f s t J W on (freshZero F J C x)
    WithLp.toLp 2 (fun i => z i (still N p (cells J) d r l) (zeroSocket C F J) (dark d)))

def bitIndicate : Reader.Counts × (Word d → Option (Sym2 (Fin n))) :=
  (Deck.fee (H.readDeck hu f s J) + (0,endpointCost n u p J),fun x =>
    let z := H.lastRead hu f s J W true (ready d r l (x,zero d),zeroSocket C F J)
    Halo.endpoints h p J x z.1.1.2)

set_option synthInstance.maxSize 8192 in
theorem bitPulse_spec :
    let x := L.zeroPulse F s t J W
    let y := H.bitPulse hu f s t J W
    Reader.Within 5 x.1 y.1 ∧ y.2 = x.2 := by
  dsimp only [bitPulse,Leads.zeroPulse,Halo.pulse]
  rw [shellPrice_eq]
  refine ⟨augmented bank (H.move_implements hu f s J) raw (price h t p r l J),?_⟩
  funext on x
  rw [H.turn_eq]

set_option synthInstance.maxSize 8192 in
theorem bitIndicate_spec :
    let x := L.zeroIndicate F s J W
    let y := H.bitIndicate hu f s J W
    Reader.Within 5 x.1 y.1 ∧ y.2 = x.2 := by
  dsimp only [bitIndicate]
  refine ⟨augmented bank (H.read_implements hu f s J) raw (endpointCost n u p J),?_⟩
  funext x
  rw [H.lastRead_eq]
  rfl

variable {keep : Fin n → Fin n → Bool} [Fintype Z] [DecidableEq A]
  (hc : C.Fits) (hf : (Screen.guard hu f).Agrees h keep)
  (O : A → Word r) (hw : ∀ i, W (P.address i) = O i)
include hc hf hw

theorem turn_clean (on : Bool) (x : Field d r l) :
    H.turn hu f s t J W on (freshZero F J C x) =
      freshZero F J C ((H.bitPulse hu f s t J W).2 on x) := by
  have he := (H.bitPulse_spec hu f s t J W).2
  rw [L.zeroPulse_eq F s t J W hc hf O hw] at he
  rw [H.turn_eq,he]
  exact L.pulse_reset F s t J W hc hf O hw on x

theorem read_clean (mark : Fin n → Bool) (on : Bool) (x : Bay d r l) :
    H.lastRead hu f s J W on (x,zeroSocket C F J) =
      ((J.face h keep mark).fetch B s O on x,zeroSocket C F J) := by
  rw [H.lastRead_eq]
  exact L.read_reset F s J W hc hf O hw on x

end PathPrinting.Physical.LocalBit.Harness
