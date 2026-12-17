module

public import PathPrinting.ArborGateLift
public import PathPrinting.ArborLastGate
public import PathPrinting.ArborLocalMirror

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {I J K L : Type}

def Probe.binary (u w : Source I J) (f : Bool → Bool → Bool) : Probe I J :=
  ⟨fun k => if k = 0 then u else w, fun y => f (y 0) (y 1)⟩

theorem Probe.binary_value (u w : Source I J) (f : Bool → Bool → Bool)
    (x : Bits I) (z : Bits J) :
    (Probe.binary u w f).value x z = f (u.get x z) (w.get x z) := rfl

/-- A phase has five taps and a truth table, but no destination. -/
abbrev Sign (I J : Type) := Probe I J

noncomputable def Sign.act (x : Bits I) (p : Sign I J) (v : Bits J → ℝ) (z : Bits J) : ℝ :=
  if p.value x z then -v z else v z

/-- The left table controls an XOR; the right controls a sign. Addresses
belong to the wired instructions, not to this alphabet. -/
abbrev Opcode := Truth ⊕ Truth

theorem opcode_count : Fintype.card Opcode = 2 * 2^32 := by
  rw [Fintype.card_sum, truth_count, two_mul]

inductive SignedGate (I J : Type) where
  | toggle (gate : Gate I J)
  | sign (phase : Sign I J)

def SignedGate.opcode : SignedGate I J → Opcode
  | .toggle g => .inl g.probe.table
  | .sign p => .inr p.table

def SignedGate.mount (a : Place I J K L) : SignedGate I J → SignedGate K L
  | .toggle g => .toggle (g.mount a)
  | .sign p => .sign (p.mount a)

theorem SignedGate.mount_opcode (a : Place I J K L) (g : SignedGate I J) :
    (g.mount a).opcode = g.opcode := by
  cases g <;> rfl

noncomputable def SignedGate.act [DecidableEq J] (x : Bits I)
    (g : SignedGate I J) (v : Bits J → ℝ) (z : Bits J) : ℝ :=
  match g with
  | .toggle g => v (g.act x z)
  | .sign p => Sign.act x p v z

def SignedGate.perm [DecidableEq J] (x : Bits I) : SignedGate I J → Equiv.Perm (Bits J)
  | .toggle g => ⟨g.act x, g.act x, g.inv x, g.inv x⟩
  | .sign _ => Equiv.refl _

def SignedGate.negative (x : Bits I) (g : SignedGate I J) (z : Bits J) : Bool :=
  match g with
  | .toggle _ => false
  | .sign p => p.value x z

theorem SignedGate.act_eq [DecidableEq J] (x : Bits I) (g : SignedGate I J)
    (v : Bits J → ℝ) (z : Bits J) :
    g.act x v z = if g.negative x z then -v (g.perm x z) else v (g.perm x z) := by
  cases g <;> rfl

noncomputable def SignedGate.run [DecidableEq J] (x : Bits I) :
    List (SignedGate I J) → (Bits J → ℝ) → Bits J → ℝ
  | [], v => v
  | g :: gs, v => SignedGate.run x gs (g.act x v)

private theorem Place.Fits.signedAct [DecidableEq J] [DecidableEq L]
    {a : Place I J K L} {x : Bits I} {y : Bits K} {pack : Bits J → Bits L}
    (h : a.Fits x y pack) (g : SignedGate I J) (v : Bits L → ℝ) (z : Bits J) :
    (g.mount a).act y v (pack z) = g.act x (v ∘ pack) z := by
  cases g with
  | toggle g =>
    change v ((g.mount a).act y (pack z)) = v (pack (g.act x z))
    rw [h.act]
  | sign p =>
    change (if (p.mount a).value y (pack z) then -v (pack z) else v (pack z)) =
      if p.value x z then -v (pack z) else v (pack z)
    rw [h.probe]

private theorem Place.Fits.signedRun [DecidableEq J] [DecidableEq L]
    {a : Place I J K L} {x : Bits I} {y : Bits K} {pack : Bits J → Bits L}
    (h : a.Fits x y pack) (c : List (SignedGate I J)) (v : Bits L → ℝ) (z : Bits J) :
    SignedGate.run y (c.map (SignedGate.mount a)) v (pack z) =
      SignedGate.run x c (v ∘ pack) z := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih =>
    change SignedGate.run y (gs.map (SignedGate.mount a)) ((g.mount a).act y v) (pack z) =
      SignedGate.run x gs (g.act x (v ∘ pack)) z
    rw [ih]
    exact congrArg (fun w => SignedGate.run x gs w z) (funext (h.signedAct g v))

def closingSign (on b : Source I J) : Sign I J :=
  Probe.binary on b (fun a c => a && !c)

/-- The closing phase mixes neither the addressed work nor the Bay spectators. -/
theorem closingSign_act {d r l : ℕ} (on b : Source I J) (x : Bits I) (w : Bits J)
    (v : Bits J → Bay d r l → ℝ) (z : Bay d r l) :
    Sign.act x (closingSign on b) (fun k => v k z) w =
      Halo.signAction (on.get x w) (b.get x w) (v w) z := by
  cases ho : on.get x w <;> cases hb : b.get x w <;>
    simp [closingSign, Sign.act, Probe.binary_value, Halo.signAction, ho, hb]

def middleGate (go flag : I) : Gate I Unit :=
  Gate.binary () (.input go) (.input flag) Bool.and (by simp) (by simp)

/-- The empty-test bit is supplied. This is just the central branch operation. -/
def middleCode (go flag : I) : List (SignedGate I Unit) :=
  [.toggle (middleGate go flag), .sign (Probe.binary (.input go) (.input flag) Bool.and)]

theorem middleCode_opcodes (go flag : I) :
    (middleCode go flag).map SignedGate.opcode =
      [.inl (fun t => t 0 && t 1), .inr (fun t => t 0 && t 1)] := rfl

theorem middleGate_preserves [DecidableEq L] (a : Place I Unit K L) (go flag : I)
    (y : Bits K) (w : Bits L) (k : L) (hk : k ≠ a.put ()) :
    ((middleGate go flag).mount a).act y w k = w k :=
  Function.update_of_ne hk _ _

theorem middleGate_controls [DecidableEq L] (a : Place I Unit K L) (go flag : I)
    (y : Bits K) (w : Bits L) (i : I) :
    (a.view i).get y (((middleGate go flag).mount a).act y w) = (a.view i).get y w := by
  cases hv : a.view i with
  | low | input => rfl
  | work k =>
    exact middleGate_preserves a go flag y w k
      (fun e => a.sep i () (hv.trans (congrArg Source.work e)))

theorem middleCode_act (go flag : I) (x : Bits I) (v : Bits Unit → ℝ) (b : Bool) :
    SignedGate.run x (middleCode go flag) v (fun _ => b) =
      if x go && x flag then -v (fun _ => !b) else v (fun _ => b) := by
  have hg : (middleGate go flag).act x (fun _ => b) = fun _ => b ^^ (x go && x flag) := by
    funext k
    cases k
    rw [middleGate, Gate.binary_act, Function.update_self]
    rfl
  change (if (Probe.binary (.input go) (.input flag) Bool.and).value x (fun _ : Unit => b)
    then -v ((middleGate go flag).act x (fun _ => b))
    else v ((middleGate go flag).act x (fun _ => b))) = _
  rw [Probe.binary_value, hg]
  simp only [Source.get]
  by_cases h : (x go && x flag) = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

/-- The same two instructions work for either enable sector and every slot,
at any placement whose work and input views fit the branch slice. -/
theorem middleCode_middle_mounted [DecidableEq L] {p q : ℕ}
    {a : Place I Unit K L} {x : Bits I} {y : Bits K} {pack : Bits Unit → Bits L}
    (h : a.Fits x y pack) (go flag : I) (v : Bits L → Fin (2^(p+q)) → ℝ)
    (b : Bool) (j : Fin (2^(p+q))) (hf : x flag = (Halo.empty (p+q)).bit j) :
    SignedGate.run y ((middleCode go flag).map (SignedGate.mount a))
      (fun w => v w j) (pack (fun _ => b)) =
      Halo.middle p q (x go) (fun z => v (pack (fun _ => z.1)) z.2) (b,j) := by
  rw [h.signedRun, middleCode_act, Halo.middle, hf]
  rfl

theorem middleCode_middle {p q : ℕ} (go flag : I) (x : Bits I)
    (v : Halo.Aisle p q → ℝ) (b : Bool) (j : Fin (2^(p+q)))
    (hf : x flag = (Halo.empty (p+q)).bit j) :
    SignedGate.run x (middleCode go flag) (fun w => v (w (),j)) (fun _ => b) =
      Halo.middle p q (x go) v (b,j) := by
  rw [middleCode_act, Halo.middle, hf]

end PathPrinting.Physical.LocalBit
