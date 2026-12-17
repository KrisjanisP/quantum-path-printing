module

public import PathPrinting.ArborBorn
public import PathPrinting.ArborLoad

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped GraphFlow

structure Front (n p : ℕ) where
  span : ℕ
  panel : Panel n (digits n) p span
  loader : PinProgram span

variable {n p q : ℕ} {X : Type}

namespace Front

abbrev names (n : ℕ) := indexLabel (naming n)

def attached (q : ℕ) (owners : Fin 2 → Option (Fin n))
    (loader : PinProgram (digits n+1+(p+q))) : Front n p :=
  ⟨_,.live q owners,loader⟩

def solo (p q : ℕ) (x : Fin n) : Front n p :=
  let e := pinWords (names n) p q (fun _ : Unit => x) (Function.injective_of_subsingleton _)
  attached q (fun _ => some x) (.single (e ()))

def owners (x y : Fin n) := fun i : Fin 2 => some (if i = 0 then x else y)

def pairPins (x y : Fin n) := fun i : Bool => if i then x else y

theorem pair_inj {x y : Fin n} (h : x ≠ y) : Function.Injective (pairPins x y) := by
  intro i j
  cases i <;> cases j <;> simp [pairPins,h,h.symm]

def duo (p q : ℕ) (x y : Fin n) (neg : Bool) (h : x ≠ y) : Front n p :=
  attached q (owners x y) (scanPair (pinWords (names n) p q (pairPins x y) (pair_inj h)) neg)

/-- In the collision case the antisymmetric input is fixed. Keep the two
coin images distinct by a constant all-zero/all-one pair, and issue no fetch. -/
def idlePins (hu : 0 < digits n) : Bool ↪ Word (27*digits n) where
  toFun b _ := b
  inj' := fun _ _ h => congrFun h ⟨0,by omega⟩

def idle (p : ℕ) (hu : 0 < digits n) : Front n p :=
  ⟨_,.idle,scanPair (idlePins hu) true⟩

def choose (p q : ℕ) (hu : 0 < digits n) : Mount n → Front n p
  | .one x _ => solo p q x
  | .two x y neg => if h : x = y then idle p hu else duo p q x y neg h

variable (R : Front n p) (L : WalkReadout (Fin n) X) (G : SimpleGraph (Fin n))
  (P : Ports G p) (keep : Fin n → Fin n → Bool) (test : Fin n → Bool)

/-- Only the proof witnesses (embedding and reference evolution) can
depend on the graph. The loader, panel, address width and masks are fixed. -/
def Fitted (H : Physical.Head (Fin n) p R.span) : Prop :=
  ∃ (e : L.Slot ↪ Word R.span) (U : State R.span →L[ℝ] State R.span),
    let M : Rig L.Slot := ⟨_,e,R.loader,U⟩
    L.Correct P (names n) M ∧ L.Installed P (names n) ⟨M,H⟩

theorem owners_eq (x y v : Fin n) :
    (∃ i : Fin 2, owners x y i = some v) ↔ ∃ i : Bool, pairPins x y i = v := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨decide (i = 0),by simpa [owners,pairPins] using hi⟩
  · rintro ⟨i,hi⟩
    cases i
    · exact ⟨1,congrArg some hi⟩
    · exact ⟨0,congrArg some hi⟩

end Front

namespace Line
variable {a : ℕ} (L : Line n a X)

def front (p : ℕ) (hu : 0 < digits n) : Front n p :=
  Front.choose p (Nat.log 2 L.height) hu L.pins

end Line
end PathPrinting.Forest.Arbor
