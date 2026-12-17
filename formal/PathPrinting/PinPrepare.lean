module

public import PathPrinting.PinWord
public import PathPrinting.WireImage
public import PathPrinting.LocalFourier
public import PathPrinting.SlotMinimum

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots Ripple

variable {d : ℕ} {I : Type}

def parked (e : I ↪ Word d) : I ↪ Bool × Word d where
  toFun i := (false,e i)
  inj' := fun _ _ h => e.injective (congrArg Prod.snd h)

def coinIn (d : ℕ) : Bool ↪ Bool × Word d where
  toFun b := (b,zero d)
  inj' := fun _ _ h => congrArg Prod.fst h

def blank (d : ℕ) (z : Bool × Word d) : ℝ :=
  if z.1 = false ∧ z.2 = zero d then 1 else 0

def coinH (x : Bool × Word d → ℝ) (z : Bool × Word d) :=
  ∑ b : Bool, Comparison.hadamardBit (if z.1 then 1 else 0) (if b then 1 else 0) * x (b,z.2)

def markCoin (neg : Bool) (x : Bool × Word d → ℝ) (z : Bool × Word d) :=
  if neg && !z.1 then -x z else x z

def signOf (neg : Bool) : ℝ := if neg then -1 else 1

theorem coinH_blank (d : ℕ) (neg : Bool) :
    markCoin neg (coinH (blank d)) =
      inject (coinIn d) (fun b => scale * signs (signOf neg) b) := by
  funext ⟨b,w⟩
  by_cases hw : w = zero d
  · subst w
    change _ = inject (coinIn d) _ (coinIn d b)
    rw [inject_apply]
    cases neg <;> cases b <;>
      simp [markCoin,coinH,blank,Comparison.hadamardBit,scale,signs,signOf]
  · have hn : ¬∃ b', coinIn d b' = (b,w) :=
      fun ⟨_,h⟩ => hw (congrArg Prod.snd h.symm)
    rw [inject_outside _ _ _ hn]
    simp [markCoin,coinH,blank,hw]

inductive PinProgram (d : ℕ) where
  | single (w : Word d)
  | pair (a : Bool → Word d) (i : Fin d) (neg : Bool)

def PinProgram.run : PinProgram d → Bool × Word d → ℝ
  | .single w => permute (loader (fun _ => w)) (blank d)
  | .pair a i neg => permute (loadPair a i) (markCoin neg (coinH (blank d)))

/-- One controlled XOR per bit. A pair adds H, a possibly inactive
phase and the final one-bit predicate XOR to clear the coin. -/
def PinProgram.price : PinProgram d → ℕ
  | .single w => (loaderGates (fun _ => w)).length
  | .pair a _ _ => (loaderGates a).length + 3

theorem PinProgram.bound (P : PinProgram d) : P.price ≤ d+3 := by
  cases P <;> simp [price,loaderGates_length]

theorem PinProgram.pair_eq (a : Bool ↪ Word d) (i : Fin d)
    (hi : a false i ≠ a true i) (neg : Bool) :
    (PinProgram.pair a i neg).run =
      inject (parked a) (fun b => scale * signs (signOf neg) b) := by
  rw [run,coinH_blank]
  exact permute_between (coinIn d) (parked a) (loadPair a i) (loadPair_apply a i hi) _

theorem PinProgram.single_eq (a : Unit ↪ Word d) :
    (PinProgram.single (a ())).run = inject (parked a) (fun _ => (1:ℝ)) := by
  let e : Unit ↪ Bool × Word d :=
    ⟨fun _ => (false,zero d),fun _ _ _ => Subsingleton.elim _ _⟩
  have he : blank d = inject e (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : ∃ i, e i = z
    · obtain ⟨i,rfl⟩ := hz
      rw [inject_apply]
      change blank d (false,zero d) = 1
      simp [blank]
    · rw [inject_outside _ _ _ hz]
      have hn : ¬ (z.1 = false ∧ z.2 = zero d) :=
        fun h => hz ⟨(),Prod.ext h.1.symm h.2.symm⟩
      simp [blank,hn]
  rw [run,he]
  apply permute_between
  rintro ⟨⟩
  rw [loader_apply]
  apply Prod.ext
  · rfl
  · funext i
    change (false ^^ a () i) = a () i
    simp

end PathPrinting.Physical
