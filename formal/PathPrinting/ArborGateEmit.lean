module

public import PathPrinting.ArborGateBin
public import PathPrinting.ArborGateSelect

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

variable {u p : ℕ}

abbrev EmitIn (u p : ℕ) := Fin u ⊕ Unit ⊕ Unit ⊕ Fin p

def emitIn (x : Emit.Input u p) : Bits (EmitIn u p) :=
  glue (binaryWord x.vertex) (glue (single x.lead) (glue (single x.back) (binaryWord x.port)))

abbrev EmitRail (u p : ℕ) := SelectRail u p ⊕ Unit ⊕ Fin (1+(u+p))

def emitBank (u p : ℕ) : Emit.Label u p ≃ Bits (EmitRail u p) :=
  join (selectBank u p) (join single (Equiv.refl _))

def emitView : SelectIn u p → Source (EmitIn u p) (EmitRail u p)
  | .inl i => .input (.inl i)
  | .inr (.inl ()) => .input (.inr (.inl ()))
  | .inr (.inr (.inl _)) => .low
  | .inr (.inr (.inr i)) => .input (.inr (.inr (.inr i)))

def emitPlace (u p : ℕ) : Place (SelectIn u p) (SelectRail u p) (EmitIn u p) (EmitRail u p) :=
  ⟨Sum.inl, Sum.inl_injective, emitView, by rintro (i | (⟨⟩ | (i | i))) j <;> simp [emitView]⟩

private theorem emitPlace_fits (x : Emit.Input u p) (v : Bits (Unit ⊕ Fin (1+(u+p)))) :
    (emitPlace u p).Fits (selectIn x.query) (emitIn x) (fun z => glue z v) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · rintro (i | (⟨⟩ | (i | i))) z <;> rfl
  · rintro z z' (j | j) h
    · exact (h j rfl).elim
    · rfl

abbrev emitPermit : EmitRail u p := .inr (.inl ())

def emitPayload (i : Fin (u+p)) : Source (EmitIn u p) (EmitRail u p) :=
  Fin.addCases (fun j => .input (.inl j)) (fun j => .input (.inr (.inr (.inr j)))) i

def emitPut (i : Fin (1+(u+p))) : Gate (EmitIn u p) (EmitRail u p) :=
  Fin.addCases
    (fun j => Gate.unary (.inr (.inr (Fin.castAdd (u+p) j))) (.work emitPermit) id
      (by simp [emitPermit]))
    (fun j => Gate.binary (.inr (.inr (Fin.natAdd 1 j))) (.work emitPermit) (emitPayload j)
      (· && ·) (by simp [emitPermit]) (by
        induction j using Fin.addCases <;> simp [emitPayload])) i

/-- Every logical emit instruction becomes a single fixed-size gate. -/
def emitGate : Emit.Gate u p → Gate (EmitIn u p) (EmitRail u p)
  | .test g => (selectGate (zero _) g).mount (emitPlace u p)
  | .permit => ⟨emitPermit,
      ⟨![.input (.inr (.inl ())), .input (.inr (.inr (.inl ()))),
          .work (.inl (.inl (.inr ()))), .low, .low],
        fun y => y 0 && y 1 && y 2⟩,
      by intro k; fin_cases k <;> simp [emitPermit]⟩
  | .put i => emitPut i

private theorem emit_update_single (t b : Bool) :
    Function.update (single t) () b = single b := by
  funext ⟨⟩
  rw [Function.update_self]
  rfl

private theorem emitPayload_get (x : Emit.Input u p) (j : Fin (u+p)) (z : Bits (EmitRail u p)) :
    (emitPayload j).get (emitIn x) z = x.bit (Fin.natAdd 1 j) := by
  induction j using Fin.addCases <;>
    simp only [emitPayload, Fin.addCases_left, Fin.addCases_right, Emit.Input.bit,
      Source.get, emitIn, glue, Fin.append_right, Fin.append_left, digits_val, binaryWord]

private theorem emitPut_act (x : Emit.Input u p) (i : Fin (1+(u+p))) (z : Emit.Label u p) :
    (emitPut i).act (emitIn x) (emitBank u p z) = emitBank u p ((Emit.Gate.put i).act x z) := by
  rcases z with ⟨c,t,v⟩
  induction i using Fin.addCases with
  | left j =>
    rw [emitPut, Fin.addCases_left, Gate.unary_act]
    let k := Fin.castAdd (u+p) j
    change Function.update (glue (selectBank u p c) (glue (single t) v))
      (Sum.inr (Sum.inr k)) (v k ^^ t) =
        glue (selectBank u p c) (glue (single t) (Function.update v k (v k ^^ (t && x.bit k))))
    rw [glue_update_right, glue_update_right]
    simp only [k, Emit.Input.bit, Fin.append_left, Bool.and_true]
  | right j =>
    rw [emitPut, Fin.addCases_right, Gate.binary_act, emitPayload_get]
    let k := Fin.natAdd 1 j
    change Function.update (glue (selectBank u p c) (glue (single t) v))
      (Sum.inr (Sum.inr k)) (v k ^^ (t && x.bit k)) =
        glue (selectBank u p c) (glue (single t) (Function.update v k (v k ^^ (t && x.bit k))))
    rw [glue_update_right, glue_update_right]

theorem emit_act (x : Emit.Input u p) (g : Emit.Gate u p) (z : Emit.Label u p) :
    (emitGate g).act (emitIn x) (emitBank u p z) = emitBank u p (g.act x z) := by
  cases g with
  | put i => exact emitPut_act x i z
  | permit =>
    rcases z with ⟨⟨c,l⟩,t,v⟩
    change Function.update (glue (selectBank u p (c,l)) (glue (single t) v))
      (Sum.inr (Sum.inl ())) (t ^^ (x.lead && x.back && c.2)) =
      glue (selectBank u p (c,l)) (glue (single (t ^^ (x.lead && x.back && c.2))) v)
    rw [glue_update_right, glue_update_left, emit_update_single]
  | test g =>
    rcases z with ⟨c,t,v⟩
    exact ((emitPlace_fits x (glue (single t) v)).act (selectGate (zero _) g) (selectBank u p c)).trans
      (congrArg (fun w => glue w (glue (single t) v)) (select_act (zero _) x.query g c))

end PathPrinting.Physical.LocalBit
