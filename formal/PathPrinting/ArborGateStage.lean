module

public import PathPrinting.ArborGateRotor

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader.Pulse
open LocalBit Ripple

variable {d r l b k : ℕ} (u : Pulse d r l)

/-- Both controls, all three scans, and both rotations use one fixed
instruction sequence. Disabled branches still execute every turn. -/
def gatedEnter (k : ℕ) (g : Stage b) :
    Counts × (Bank b (k+1) (Field d r l) → Bool → Bool → Bank b k (Field d r l)) :=
  let t := u.train b g.turns
  (t.1,fun x e q a f =>
    let v := x e (Fin.cons (advance e q a) f)
    fun z => markWave g.tag e (fun w =>
      rotor g.rotations e (scanWave g.test e (t.2 e
        (scanWave g.test e (rotor g.rotations e (v (Fin.cons w z))))))) q)

theorem gatedEnter_eq (k : ℕ) (g : Stage b) : u.gatedEnter k g = u.enter k g := by
  dsimp only [gatedEnter,enter]
  rw [train_eq]
  refine Prod.ext rfl ?_
  funext x e q a f z
  cases e <;> simp only [advance_eq,markWave_eq,rotor_eq,scanWave_eq,
    Bool.false_eq_true,↓reduceIte]

def gatedLeave (y : Bool → Bool → Bank b k (Field d r l)) : Bank b (k+1) (Field d r l) :=
  fun e a f => y e (f 0) (advance e (f 0) (a 0)) (Fin.tail a) (Fin.tail f)

theorem gatedLeave_eq (y : Bool → Bool → Bank b k (Field d r l)) : gatedLeave y = leave y := by
  funext e a f
  rw [gatedLeave,leave,advance_eq]

def gateBill (g : Stage b) (w : ℕ) (t : Bill) : Bill :=
  ⟨2*g.rotations.length + t.hadamards,
    2*scanLength g.test + scanLength g.tag + 2 + t.toggles, g.turns+t.turns,w+t.writes⟩

theorem gateBill_eq (g : Stage b) (w : ℕ) (t : Bill) : gateBill g w t = g.bill w t := by
  simp only [gateBill,Stage.bill,scanLength_eq]

end PathPrinting.Physical.Reader.Pulse
