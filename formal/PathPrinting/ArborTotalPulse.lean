module

public import PathPrinting.ArborWavePulse

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Forest Halo
open scoped Classical

variable {N n d p r l : ℕ} {A T Z G Y : Type}
  {e : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip e B T Z}
  (L : Ingress.Leads P C) (F : Ingress.Guard (Nat.clog 2 N) G Y) (s : Fin n)
  (f : TagFields N) (J : Panel n (Nat.clog 2 N) p d)
  {keep : Fin n → Fin n → Bool} {mark : Fin n → Bool}
  [Fintype Z] [DecidableEq A] (hc : C.Fits) (hf : F.Agrees e keep)
  (O : A → Word r) (W : Word (Nat.clog 2 N+p) → Word r) (hw : ∀ a, W (P.address a) = O a)

include hc hf hw

/-- The extended operation is applied to an arbitrary input field.
Every non-home coefficient of the three auxiliary banks vanishes. -/
theorem Ingress.Leads.pulse_docked (on : Bool) (x : Field d r l) :
    let S := L.reader F s J
    let w := fun y : Ingress.Socket Z Y (Nat.clog 2 N) p (Ingress.cells J) => Selector.raw W y.1
    extended e f J on S w (fresh J S x) = fresh J S ((pulse e f J S w).2 on x) := by
  intro S w
  let a := opening n p f on J x
  let H := J.face e keep (fun _ => false)
  let z := Ripple.permute (H.shift B s O on) a.ofLp
  have hg := L.docked_wave F s (fun _ => false) hc hf J O W hw on a.ofLp
  change Ripple.permute ((S.move.run w).2.2 on) (Ripple.inject (Reader.dock S.home d r l) a.ofLp) =
    Ripple.inject (Reader.dock S.home d r l) z at hg
  have he : (pulse e f J S w).2 on x = WithLp.toLp 2 (closing e p on J z) := by
    change WithLp.toLp 2 (closing e p on J fun y =>
      Ripple.permute ((S.move.run w).2.2 on) (Ripple.inject (Reader.dock S.home d r l) a.ofLp)
        (Reader.dock S.home d r l y)) = _
    simp only [hg,Ripple.inject_apply]
  rw [he]
  exact three_docked (launch_load f J on x) (transit_load hg) (finale_load e J on z)
    (launch_zero e f J on) rfl (finale_zero e J on)

/-- Mark agreement is required only on genuine vertex labels. The
disabled sector is the identity even for dirty destinations and replies. -/
theorem Ingress.Leads.pulse_step
    (hm : ∀ a, (targets N f p).bit (Fin.castLE e a) = mark a)
    (on : Bool) (x : Field d r l) :
    let S := L.reader F s J
    let w := fun y : Ingress.Socket Z Y (Nat.clog 2 N) p (Ingress.cells J) => Selector.raw W y.1
    let H := J.face e keep mark
    (pulse e f J S w).2 on x = if on then H.step B O s x else x := by
  intro S w H
  have hg := L.docked_wave F s mark hc hf J O W hw on (H.firstHalf on x).ofLp
  change Ripple.permute ((S.move.run w).2.2 on)
      (Ripple.inject (Reader.dock S.home d r l) (H.firstHalf on x).ofLp) =
    Ripple.inject (Reader.dock S.home d r l)
      (Ripple.permute (H.shift B s O on) (H.firstHalf on x).ofLp) at hg
  rw [pulse_eq keep e f J S w hm,← H.controlled B s O on x]
  apply WithLp.ofLp_injective
  funext y
  let i := Reader.dock S.home d r l y
  have hs : Ripple.permute ((S.move.run w).2.2 on)
      (Ripple.inject (Reader.dock S.home d r l) (H.firstHalf on x).ofLp) i =
      Ripple.permute (H.shift B s O on) (H.firstHalf on x).ofLp y :=
    (congrFun hg i).trans (Ripple.inject_apply _ _ y)
  exact congrArg (fun t => if H.lastSign on y then t else -t) hs

end PathPrinting.Physical
