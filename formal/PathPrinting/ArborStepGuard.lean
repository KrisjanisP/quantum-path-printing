module

public import PathPrinting.ArborGuard
public import PathPrinting.ArborScale
public import PathPrinting.ArborCell
public import PathPrinting.ArborStepSite

@[expose] public section
namespace PathPrinting.Forest.Arbor

open CutPlan

variable {V : Type} [Fintype V] (b : Setup V) (T a : ℕ)

/-- Check exactly the store's round-trip conditions, using executable
equality on stamps and frames rather than classical decidability. -/
def stepStore (u : Raw b.s T a) (lim : Limits) (B m : ℕ) : Store V lim B :=
  let n := Fintype.card V
  let j := baseLog n
  let depth := (startLog n (a+3) T+j-1)/j
  let r := numericNames n
  let L := numericTags n a
  let rows := numericRows n a
  let stamps : Fin rows → ℕ := u.stamps
  let frames : List (Frame r L) := u.frames
  let image := putArray (m := rows) lim.stamp stamps ++ Frame.bits lim.frame frames
  let d := getArray lim.stamp rows image
  letI : DecidableEq (Direction.Code r L) := fun x y =>
    decidable_of_iff (x.pos = y.pos ∧ x.exponent = y.exponent ∧ x.index = y.index)
      (by cases x; cases y; simp only [Direction.Code.mk.injEq])
  letI : DecidableEq (Frame r L) := fun x y =>
    decidable_of_iff (x.remaining = y.remaining ∧ x.tag = y.tag)
      (by cases x; cases y; simp only [Frame.mk.injEq])
  letI : DecidableEq (Fin rows → ℕ) := Fintype.decidablePiFintype
  letI : Decidable (u.Fits lim) := by
    change Decidable (frames.length ≤ depth ∧ image.length ≤ lim.size ∧
      d.1 = stamps ∧ Frame.read r L lim.frame frames.length d.2 = some (frames,[]))
    infer_instance
  if h : u.Fits lim ∧ m ≤ B then
    some (u.phase.bit,u.pin,
      ⟨u.frames.length,Nat.lt_succ_of_le ((u.depth_le lim).trans h.1.2.1)⟩,
      Buffer.ofList image h.1.2.1,⟨m,Nat.lt_succ_of_le h.2⟩)
  else none

theorem stepStore_eq (u : Raw b.s T a) (lim : Limits) (B m : ℕ) :
    stepStore b T a u lim B m = u.store lim B m := by
  by_cases h : u.Fits lim ∧ m ≤ B
  · simp only [stepStore,Control.store,dite_eq_left h,Control.image]
    rfl
  · simp only [stepStore,Control.store,dite_eq_right h]

def stepStart : WorkCell V T a :=
  stepStore b T a ⟨.enter,[],fun _ => 0,b.s⟩
    (memory (Fintype.card V) (a+3)) (counterCap (Fintype.card V) T) 0

theorem stepStart_eq : stepStart b T a = (relay b T a).start := by
  rw [stepStart,stepStore_eq]
  rfl

def stepUnpack (lim : Limits) (B : ℕ) (z : Option (Cell V lim B)) :
    Option (Raw b.s T a × ℕ) := do
  let (phase,x,depth,bits,m) ← z
  let n := Fintype.card V
  let (A,tail) := getArray lim.stamp (numericRows n a) bits.bytes
  let (s,_) ← Frame.read (numericNames n) (numericTags n a) lim.frame depth.val tail
  return (⟨if phase then .back else .enter,s,A,x⟩,m.val)

theorem stepUnpack_eq (lim : Limits) (B : ℕ) (z : Option (Cell V lim B)) :
    stepUnpack b T a lim B z = (shape b.s T a).unpack (names V) (tags V a) z :=
  rfl

/-- The visit charge in `tick`: an entrance visits one level, a return
visits none. The height is computed from the numerical scale. -/
def stepCharge (u : Raw b.s T a) : ℕ :=
  match u.phase with
  | .enter =>
    let n := Fintype.card V
    numericN n ^ 6 * Forest.scale (startLog n (a+3) T) (baseLog n) u.frames.length
  | .back => 0

theorem stepCharge_eq (u : Raw b.s T a) :
    stepCharge b T a u = Calls.charge (shape b.s T a) u.visit := by
  rcases u with ⟨phase,s,A,x⟩
  cases phase <;> rfl

/-- The continuation of `Arbor.tick` after the move, using its already
checked visit counter `m`. -/
def stepGuard (lim : Limits) (B : ℕ) (write : Bool) (m : ℕ) :
    Move b.s T a → Tick V (Store V lim B)
  | none => .inl true
  | some (y,out) => .inr (if write then out.head? else none,stepStore b T a y lim B m)

theorem stepGuard_eq (lim : Limits) (B : ℕ) (write : Bool) (m : ℕ) (o : Move b.s T a) :
    stepGuard b T a lim B write m o =
      (match o with
      | none => .inl true
      | some (y,out) => .inr (if write then out.head? else none,y.store lim B m)) := by
  rcases o with _ | ⟨y,out⟩
  · rfl
  · simp only [stepGuard,stepStore_eq]

end PathPrinting.Forest.Arbor
