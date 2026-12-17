module

public import PathPrinting.ArborGateFeed

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit
open scoped Classical

variable {n a D r l : ℕ} {A T Z M X : Type} [DecidableEq M] {s : Fin n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} (H : Harness L M) (O : A → Word r)
  (W : Word (digits n+Nat.clog 2 D) → Word r) (ha : a+22 ≤ digits n)

/-- Every gate used for a public reset is an ordinary one-bit gate.
The same selector and socket layout apply in the final read. -/
def Order.wrapperOps (M : Type) (P : Selector.Pinout (digits n) B) (s : Fin n)
    (ha : a+22 ≤ digits n) : {X : Type} → (o : Order n a X) → o.Ready → ℕ
  | _, .save _, _ | _, .flip, _ => 0
  | _, .walk J, h =>
    let v := J.imprint D (Fin.pos s) ha h
    2*(Harness.wrapper (M := M) (P := P) s v.1 a).length *
      ((Ripple.total J.width J.stages (J.engine h).cost).turns+1)

theorem Order.wrapperOps_eq (M : Type) (P : Selector.Pinout (digits n) B)
    (s : Fin n) (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    o.wrapperOps M P s ha h = o.resetFee (Ingress.resetKey P s) h := by
  cases o with
  | save | flip => rfl
  | walk J => simp only [wrapperOps,resetFee,Harness.wrapper_length]

variable (s : Fin n) (J : Line n a X) (h : J.Ready)

def Line.BitOperates : Prop :=
  let t := J.imprint D (Fin.pos s) ha h
  let v := J.decode D (Fin.pos s) ha h
  let F := Screen.guard (Line.positive ha) t.2.1
  let g := H.bitPulse (Line.positive ha) t.2.1 s t.2.2 t.1 W
  let E := v.face (naming n)
  (∀ on x, H.turn (Line.positive ha) t.2.1 s t.2.2 t.1 W on (Ingress.freshZero F t.1 C x) =
    Ingress.freshZero F t.1 C (g.2 on x) ∧ g.2 on x = if on then E.step B O s x else x) ∧
  (∀ on x, H.lastRead (Line.positive ha) t.2.1 s t.1 W on (x,Ingress.zeroSocket C F t.1) =
    (E.fetch B s O on x,Ingress.zeroSocket C F t.1)) ∧
  (∀ x, (H.bitIndicate (Line.positive ha) t.2.1 s t.1 W).2 x = E.emit B O s x)

theorem Line.bitOperates [DecidableEq A] [Fintype Z] (hc : C.Fits)
    (hw : ∀ i, W (P.address i) = O i) : J.BitOperates H O W ha s h := by
  let t := J.imprint D (Fin.pos s) ha h
  let v := J.decode D (Fin.pos s) ha h
  let hu := Line.positive ha
  let F := Screen.guard hu t.2.1
  have hf : F.Agrees (naming n) v.keep := J.screen_agrees D (Fin.pos s) ha h
  have hx := J.operates L s O W ha h hc hw
  refine ⟨fun on x => ⟨H.turn_clean hu t.2.1 s t.2.2 t.1 W hc hf O hw on x,?_⟩,
    H.read_clean hu t.2.1 s t.1 W hc hf O hw v.mark,?_⟩
  · rw [(H.bitPulse_spec hu t.2.1 s t.2.2 t.1 W).2,L.zeroPulse_eq F s t.2.2 t.1 W hc hf O hw]
    exact (hx.1 on x).2
  · rw [(H.bitIndicate_spec hu t.2.1 s t.1 W).2,L.zeroIndicate_eq F s t.1 W hc hf O hw]
    exact hx.2.1

end PathPrinting.Forest.Arbor
