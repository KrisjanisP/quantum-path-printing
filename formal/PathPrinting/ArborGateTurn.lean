module

public import PathPrinting.ArborGateQuery
public import PathPrinting.ArborGatePrice
public import PathPrinting.ArborZeroAction

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest Ingress Halo

set_option synthInstance.maxSize 65536

/-- Pull back a permutation of the data and socket, holding both
reflection workspaces fixed. -/
def reindex {I U V Y : Type} (e : Equiv.Perm (I × V)) (x : I → U → V → Y → ℝ) :=
  fun i b z c => let y := e.symm (i,z); x y.1 b y.2 c

namespace Harness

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

def wrapper (a : ℕ) :=
  resetCode M (GuardRail N a) u p (cells J) d r l (resetKey P s)

omit [DecidableEq M] in
theorem wrapper_length (a : ℕ) :
    (wrapper (M := M) (P := P) s J a).length = (AddressReset.gates (resetKey P s)).length :=
  reset_length _ _ _ _ _ _ _ _ _

variable (on : Bool)

def sweep (a : ℕ) : Equiv.Perm (Bay d r l × Socket Z (Screen.Store N a) u p (cells J)) :=
  (Deck.script (rack u p (cells J) d r l H.bank (guardBank N a))
    (Deck.bits (wrapper (P := P) s J a))).eval (fun y => Selector.raw W y.1) on

theorem sweep_eq (a : ℕ) :
    H.sweep s J W on a = Equiv.prodCongr (Equiv.refl _) (AddressReset.socketXor (resetKey P s)) :=
  reset_eval _ _ _ _ _

def lastRead : Equiv.Perm (Bay d r l × plug) :=
  let e := H.sweep s J W on a
  let m := (Deck.script bank (H.readDeck hu f s J)).eval raw on
  (e.trans m).trans e

theorem lastRead_eq : H.lastRead hu f s J W on = L.readZero F s J W on := by
  rw [lastRead,H.sweep_eq,(H.read_implements hu f s J).agrees,Leads.readZero,Script.run_eval]

noncomputable def turn (x : Bay d r l → Foyer N p (cells J) d r l → plug → Booth d → ℝ) :=
  let e := H.sweep s J W on a
  let m := (Deck.script bank (H.moveDeck hu f s J)).eval raw on
  reindex e (shell t on h J m (reindex e x))

/-- Equality on the whole extended amplitude field, before any projection,
including on idle panels and the disabled sector. -/
theorem turn_eq : H.turn hu f s t J W on = L.extendedZero F s t J W on := by
  have hm := (H.move_implements hu f s J).agrees raw on
  rw [← Script.run_eval (L.reader F s J).move] at hm
  funext x
  dsimp only [turn]
  rw [H.sweep_eq,shell_eq t on h J (L.reader F s J) raw hm]
  rfl

end Harness
end PathPrinting.Physical.LocalBit
