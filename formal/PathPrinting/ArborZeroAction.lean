module

public import PathPrinting.ArborHomeTurn
public import PathPrinting.ArborLamp

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Ingress
open Forest Halo
open scoped Classical

variable {N n d p r l : ℕ} {A T Z G Y : Type}
  {e : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip e B T Z}
  (L : Leads P C) (F : Guard (Nat.clog 2 N) G Y) (s : Fin n)
  (f : TagFields N) (J : Panel n (Nat.clog 2 N) p d)
  (W : Word (Nat.clog 2 N+p) → Word r)

/-- Take the clean slice only after the entire turn, including erasure
of the initial address. The NOT sweeps are priced by the wrapper tariff. -/
def Leads.zeroPulse : Reader.Pulse d r l :=
  let g := pulse e f J (L.reader F s J) (fun y => Selector.raw W y.1)
  (g.1,fun on x =>
    let z := L.extendedZero F s f J W on (freshZero F J C x)
    WithLp.toLp 2 (fun i => z i (still N p (cells J) d r l) (zeroSocket C F J) (dark d)))

def Leads.zeroIndicate : Reader.Counts × (Word d → Option (Sym2 (Fin n))) :=
  ((L.indicate F s J (Selector.raw W)).1,fun x =>
    let z := L.readZero F s J W true (ready d r l (x,zero d),zeroSocket C F J)
    Halo.endpoints e p J x z.1.1.2)

variable {keep : Fin n → Fin n → Bool} [Fintype Z] [DecidableEq A]
  (hc : C.Fits) (hf : F.Agrees e keep)
  (O : A → Word r) (hw : ∀ a, W (P.address a) = O a)

include hc hf hw

theorem Leads.zeroPulse_eq :
    L.zeroPulse F s f J W =
      pulse e f J (L.reader F s J) (fun y => Selector.raw W y.1) := by
  refine Prod.ext rfl ?_
  funext on x
  simp only [zeroPulse,L.pulse_reset F s f J W hc hf O hw on x]
  apply WithLp.ofLp_injective
  funext i
  simp [freshZero,Halo.docked]

theorem Leads.zeroIndicate_eq :
    L.zeroIndicate F s J W = L.indicate F s J (Selector.raw W) := by
  refine Prod.ext rfl ?_
  funext x
  let a := ready d r l (x,zero d)
  let m := fun _ : Fin n => false
  have hr := L.read_reset (mark := m) F s J W hc hf O hw true a
  have hs := (L.docked F s m hc hf J O W hw true a).2
  simp only [zeroIndicate,indicate,a] at hr hs ⊢
  rw [hr,hs]

end PathPrinting.Physical.Ingress
