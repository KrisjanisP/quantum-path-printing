module

public import PathPrinting.ArborDecodeLaw
public import PathPrinting.ArborRelay

@[expose] public section
namespace PathPrinting.Physical.Chip

variable {n u p r l d : ℕ} {A T Z I : Type} {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  (C : Chip h B T Z) (req : Word d → Request (Fin n) p)
  (place : Word d → Option (Request (Fin n) p) → Word d)

abbrev Plug (I Z : Type) (d : ℕ) := I × Z × Word d
abbrev Track (I Z : Type) (d r l : ℕ) := Script (Plug I Z d) (Word d) r l d

def decodeSteps (I : Type) (c : List T) : Track I Z d r l :=
  c.map fun g => .localOp fun _ => Equiv.prodCongrRight fun x =>
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
      (involutionPerm (C.act (req x.1.1) x.2 g) (C.inv (req x.1.1) x.2 g)) (Equiv.refl _))

/-- This remaining word operation uses only the request and decoded
answer. The `place` function includes the retention test. -/
def fill (I : Type) : Op (Plug I Z d) (Word d) r l d :=
  .localOp fun _ => Equiv.prodCongrRight fun x =>
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongrRight fun z =>
      let a := place x.1.1 (readJoined h p (C.peek z))
      involutionPerm (fun w => xorWord w a) (fun w => xor_cancel w a))

def probe (I : Type) : Track I Z d r l :=
  C.decodeSteps req I C.code ++ [C.fill place I]

theorem probe_size (I : Type) :
    (C.probe req place I).count = 0 ∧ (C.probe req place I).length = C.code.length + 1 := by
  have hc : ∀ c, (C.decodeSteps req I c).count = 0 := by
    intro c
    induction c with
    | nil => rfl
    | cons g c ih => exact ih
  rw [probe,Script.count_append,hc]
  exact ⟨rfl,by simp [decodeSteps]⟩

variable (O : Plug I Z d → Word r) (on : Bool)
    (x v : Word d) (ys : Replies r l) (a : I)

theorem decodeSteps_eval (c : List T) (z : Z) (w : Word d) :
    (C.decodeSteps req I c).eval O on (((x,v),ys),a,z,w) =
      (((x,v),ys),a,c.foldl (fun t g => C.act (req x) ys g t) z,w) := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih => exact ih (C.act (req x) ys g z)

variable {C} [Fintype Z]

theorem Fits.probe_eval (f : C.Fits) :
    (C.probe req place I).eval O on (((x,v),ys),a,C.seed (zero _),zero _) =
      (((x,v),ys),a,C.seed (flagged (joined (indexLabel h) p) (B.decode (req x) ys)),
        place x (B.decode (req x) ys)) := by
  rw [probe,Script.eval_append,Equiv.trans_apply,decodeSteps_eval]
  change (((x,v),ys),a,C.run (req x) ys (C.seed (zero _)),xorWord (zero _)
    (place x (readJoined h p (C.peek (C.run (req x) ys (C.seed (zero _))))))) = _
  rw [f.decode,Emit.clear_left,C.view,readJoined_flagged,Emit.clear_left]

end PathPrinting.Physical.Chip
