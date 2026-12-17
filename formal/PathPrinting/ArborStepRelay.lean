module

public import PathPrinting.ArborBranchPocket
public import PathPrinting.ArborScale

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Scribe

private theorem relay_project_post {Ω X Y : Type} {q : Menu Ω} (d : Decoder q)
    (t : Dialogue q X) (f : X → Y) : d.project (t.post f) = (d.project t).post f := by
  rw [Dialogue.post,d.project_bind]
  rfl

variable {V : Type} [Fintype V] {a w W : ℕ}
  (decode : ∀ i : Call V a, (Fin w → Bool) → Reply i)
  (hw : (1+w)+(1+(1+w)) ≤ W) (b : Setup V) (T : ℕ)
  (start : WorkCell V T a)
  (pass : Symbol V a → Bool → WorkCell V T a →
    Stepper (uniformDecoder decode).menu (Tick V (WorkCell V T a)) (Fin W → Bool))

/-- In the draw phase only the two reply codes can suspend the turn.
In the pass phase reuse the supplied pass's code without enlarging it. -/
def relayStep (x : Desk V T a) :
    Stepper (uniformDecoder decode).menu (Tick V (Desk V T a)) (Fin W → Bool) :=
  let q := (uniformDecoder decode).menu
  match x with
  | (i,none) => match i.val with
    | 0 => Stepper.done (q := q) (fun _ => false) (.inl true)
    | j+1 =>
      let p := (askStep decode .draw).bind fun z =>
        (askStep decode (.root T z)).map (beginPass start j z)
      let c := Pocket.word w
      (p.stow (c.opt.pair c.opt.opt)).pad hw
  | (i,some (z,wr,j,r)) => match j.val with
    | 0 => Stepper.done (q := q) (fun _ => false) (finish b start i.val z wr false)
    | t+1 => (pass z wr r).map (advance b start i.val z wr t)
where
  ready (T : ℕ) (i : ℕ) : Desk V T a := (counter (attempts (Fintype.card V) a) i,none)
  busy (i : ℕ) (z : Symbol V a) (wr : Bool) (j : ℕ) (r : WorkCell V T a) : Desk V T a :=
    (counter (attempts (Fintype.card V) a) i,
      some (z,wr,counter (2*counterCap (Fintype.card V) T+1) j,r))
  beginPass (start : WorkCell V T a) (i : ℕ) (z : Symbol V a) (live : Bool) :
      Tick V (Desk V T a) :=
    .inr (none,if live then busy i z false (2*counterCap (Fintype.card V) T+1) start
      else ready T i)
  finish (b : Setup V) (start : WorkCell V T a) (i : ℕ) (z : Symbol V a) (wr ok : Bool) :
      Tick V (Desk V T a) :=
    if wr then .inl true
    else if ok then .inr (some b.s,busy i z true (2*counterCap (Fintype.card V) T+1) start)
    else .inr (none,ready T i)
  advance (b : Setup V) (start : WorkCell V T a) (i : ℕ) (z : Symbol V a) (wr : Bool)
      (j : ℕ) : Tick V (WorkCell V T a) → Tick V (Desk V T a)
    | .inl ok => finish b start i z wr ok
    | .inr (v,r) => .inr (if wr then v else none,busy i z wr j r)

theorem relayStep_realizes (x : Desk V T a) (hs : start = (relay b T a).start)
    (hp : ∀ z wr r, (pass z wr r).Realizes
      ((uniformDecoder decode).project ((relay b T a).pass z wr r))) :
    (relayStep decode hw b T start pass x).Realizes
      ((uniformDecoder decode).project ((relay b T a).step x)) := by
  subst start
  rcases x with ⟨i,_ | ⟨z,wr,j,r⟩⟩
  · cases hi : i.val with
    | zero =>
      simp only [relayStep,Relay.step,hi]
      exact Stepper.done_realizes _ _
    | succ n =>
      simp only [relayStep,Relay.step,hi]
      exact (((askStep_realizes decode .draw).bind fun z =>
        (askStep_realizes decode (.root T z)).map _).stow _).pad hw
  · cases hj : j.val with
    | zero =>
      simp only [relayStep,Relay.step,hj]
      exact Stepper.done_realizes _ _
    | succ n =>
      simp only [relayStep,Relay.step,hj]
      let f : Tick V (WorkCell V T a) → Tick V (Desk V T a) :=
        (relay b T a).skeleton.advance i.val z wr n
      let g := relayStep.advance T b (relay b T a).start i.val z wr n
      have hgf : g = f := by
        funext out
        rcases out with ok | ⟨v,t⟩ <;> rfl
      have ht := Eq.mpr (congrArg ((pass z wr r).map f).Realizes
        (relay_project_post (uniformDecoder decode) ((relay b T a).pass z wr r) f))
        ((hp z wr r).map f)
      exact Eq.mpr (congrArg (fun u => ((pass z wr r).map u).Realizes
        ((uniformDecoder decode).project (((relay b T a).pass z wr r).post f))) hgf) ht

end PathPrinting.Forest.Arbor
