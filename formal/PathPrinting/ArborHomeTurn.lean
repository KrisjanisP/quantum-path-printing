module

public import PathPrinting.ArborHomeXor

@[expose] public section
namespace PathPrinting.Physical.Ingress
open Forest Halo
open scoped Classical
set_option autoImplicit false

namespace AddressReset

variable {I U V Z R : Type} {u p q : ℕ}

/-- The NOT sweep reindexes only the socket, on every coefficient. -/
def socketWave (a : Word (u+p)) (x : I → U → Socket Z R u p q → V → ℝ) :
    I → U → Socket Z R u p q → V → ℝ :=
  fun i b z c => x i b (socketXor a z) c

theorem socketWave_docked [DecidableEq U] [DecidableEq V] [DecidableEq (Socket Z R u p q)]
    (a : Word (u+p)) (b : U) (z : Socket Z R u p q) (c : V) (x : I → ℝ) :
    socketWave a (docked b z c x) = docked b (socketXor a z) c x := by
  funext i b' z' c'
  have he : socketXor a z' = z ↔ z' = socketXor a z := by
    constructor
    · intro h
      rw [← h, socketXor_involutive]
    · intro h
      rw [h, socketXor_involutive]
  simp only [socketWave,docked,he]

end AddressReset

variable {N n d p r l : ℕ} {A T Z G R : Type}
  {e : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip e B T Z}
  (L : Leads P C) (F : Guard (Nat.clog 2 N) G R) (s : Fin n)
  (f : TagFields N) (J : Panel n (Nat.clog 2 N) p d)
  (W : Word (Nat.clog 2 N+p) → Word r)

local notation "u" => Nat.clog 2 N
local notation "bank" => Socket Z R u p (cells J)

/-- The same clean auxiliary banks as `Halo.fresh`, with just the address zeroed. -/
def freshZero (C : Chip e B T Z) [DecidableEq (Foyer N p (cells J) d r l)]
    [DecidableEq bank] [DecidableEq (Booth d)] (x : Field d r l) :
    Bay d r l → Foyer N p (cells J) d r l → bank → Booth d → ℝ :=
  docked (still N p (cells J) d r l) (zeroSocket C F J) (dark d) x.ofLp

noncomputable def Leads.extendedZero (on : Bool)
    (x : Bay d r l → Foyer N p (cells J) d r l → bank → Booth d → ℝ) :
    Bay d r l → Foyer N p (cells J) d r l → bank → Booth d → ℝ :=
  let a := resetKey P s
  AddressReset.socketWave a
    (extended e f J on (L.reader F s J)
      (fun y : bank => Selector.raw W y.1) (AddressReset.socketWave a x))

noncomputable def Leads.readZero (on : Bool) : Equiv.Perm (Bay d r l × bank) :=
  let a := Equiv.prodCongr (Equiv.refl (Bay d r l)) (AddressReset.socketXor (resetKey P s))
  (a.trans (((L.reader F s J).read.run (fun y : bank => Selector.raw W y.1)).2.2 on)).trans a

variable {keep : Fin n → Fin n → Bool} {mark : Fin n → Bool}
  [Fintype Z] [DecidableEq A] (hc : C.Fits) (hf : F.Agrees e keep)
  (O : A → Word r) (hw : ∀ a, W (P.address a) = O a)

include hc hf hw

/-- The complete turn, including its enabled and disabled sectors, restores
the zero address at every coefficient on arbitrary real input fields. -/
theorem Leads.pulse_reset (on : Bool) (x : Field d r l) :
    L.extendedZero F s f J W on (freshZero F J C x) =
      freshZero F J C ((pulse e f J (L.reader F s J)
        (fun y : bank => Selector.raw W y.1)).2 on x) := by
  have hin (y : Field d r l) :
      AddressReset.socketWave (resetKey P s) (freshZero F J C y) =
        fresh J (L.reader F s J) y := by
    rw [freshZero,AddressReset.socketWave_docked,L.socketXor_zero F s J]
    rfl
  have hout (y : Field d r l) :
      AddressReset.socketWave (resetKey P s) (fresh J (L.reader F s J) y) =
        freshZero F J C y := by
    rw [fresh,AddressReset.socketWave_docked,L.socketXor_home F s J]
    rfl
  rw [Leads.extendedZero,hin,L.pulse_docked F s f J hc hf O W hw on x,hout]

/-- The wrapped read performs the same fetch and restores the zero address. -/
theorem Leads.read_reset (on : Bool) (x : Bay d r l) :
    L.readZero F s J W on (x,zeroSocket C F J) =
      ((J.face e keep mark).fetch B s O on x,zeroSocket C F J) := by
  simp only [Leads.readZero,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply]
  rw [L.socketXor_zero F s J,(L.docked F s mark hc hf J O W hw on x).2]
  exact congrArg (fun z => (_,z)) (L.socketXor_home F s J)

end PathPrinting.Physical.Ingress
