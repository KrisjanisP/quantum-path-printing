module

public import PathPrinting.ArborGateEmit
public import PathPrinting.ArborGateLinks
public import PathPrinting.ArborIngress

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 1024

variable {u p q : ℕ}

abbrev ParseRail (u p q : ℕ) := SelectRail (p+q) 0 ⊕ EmitRail u p ⊕ Fin (1+(u+p))

def parseBank (u p q : ℕ) : Ingress.Bank u p q ≃ Bits (ParseRail u p q) :=
  join (selectBank (p+q) 0) (join (emitBank u p) (Equiv.refl _))

def parseTestLink (u p q : ℕ) : SelectIn (p+q) 0 → Link (Fin (u+1+(p+q)))
  | .inl i => .bit (Fin.natAdd (u+1) i)
  | .inr (.inl _) => .const true
  | .inr (.inr (.inl _)) => .const false
  | .inr (.inr (.inr i)) => Fin.elim0 i

private theorem parseTestLink_read (x : Word (u+1+(p+q))) :
    linked (parseTestLink u p q) x = selectIn (Ingress.fields u p q x).probe := by
  funext k
  rcases k with i | (i | (i | i))
  · exact (Link.read_bit x _).trans (Ingress.fields_slot_bit x i).symm
  · rfl
  · rfl
  · exact Fin.elim0 i

/-- The extra input is sourced from the current comparison bit when mounted. -/
def parseEmitLink (u p q : ℕ) : EmitIn u p → Link (Fin (u+1+(p+q)) ⊕ Unit)
  | .inl i => .bit (.inl (Fin.castAdd (p+q) (Fin.castAdd 1 i)))
  | .inr (.inl _) => ⟨some (.inl (Fin.castAdd (p+q) (Fin.natAdd u (0 : Fin 1)))), true⟩
  | .inr (.inr (.inl _)) => .bit (.inr ())
  | .inr (.inr (.inr i)) => .bit (.inl (Fin.natAdd (u+1) (Fin.castAdd q i)))

private theorem parseEmitLink_read (x : Word (u+1+(p+q))) (b : Bool) :
    linked (parseEmitLink u p q) (glue x (single b)) =
      emitIn ((Ingress.fields u p q x).input b) := by
  funext k
  rcases k with i | (i | (i | i))
  · exact (Link.read_bit (glue x (single b)) _).trans (Ingress.fields_vertex_bit x i).symm
  · change (x _ ^^ true) = !(Ingress.fields u p q x).aux
    rw [Ingress.fields_aux, Bool.xor_true]
  · exact Link.read_bit (glue x (single b)) _
  · rw [show linked (parseEmitLink u p q) (glue x (single b)) (.inr (.inr (.inr i))) =
        x (Fin.natAdd (u+1) (Fin.castAdd q i)) from Link.read_bit (glue x (single b)) _]
    change _ = binaryWord (indexBits p (fun j => (Ingress.fields u p q x).slot.val.testBit j.val)) i
    rw [binary_index]
    exact (Ingress.fields_slot_bit x (Fin.castAdd q i)).symm

abbrev parseFlag : ParseRail u p q := .inl (.inl (.inr ()))

def parseEmitPlace (u p q : ℕ) :
    Place (Fin (u+1+(p+q)) ⊕ Unit) (EmitRail u p) (Fin (u+1+(p+q))) (ParseRail u p q) :=
  ⟨fun j => .inr (.inl j), fun _ _ h => Sum.inl.inj (Sum.inr.inj h),
    Sum.elim Source.input (fun _ => .work parseFlag), by
      rintro (i | i) j <;> simp [parseFlag]⟩

private theorem parseEmitPlace_fits (x : Word (u+1+(p+q)))
    (a : Selector.Label (p+q) 0) (t : Word (1+(u+p))) :
    (parseEmitPlace u p q).Fits (glue x (single a.1.2)) x
      (fun z => glue (selectBank (p+q) 0 a) (glue z t)) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · rintro (i | i) z <;> rfl
  · rintro z z' (j | (j | j)) h
    · rfl
    · exact (h j rfl).elim
    · rfl

abbrev parseLead : ParseRail u p q := .inr (.inl (.inr (.inr (Fin.castAdd (u+p) (0 : Fin 1)))))

def parseChoose (home : Word (u+p)) (i : Fin (1+(u+p))) :
    Gate (Fin (u+1+(p+q))) (ParseRail u p q) :=
  Fin.addCases
    (fun j => Gate.unary (.inr (.inr (Fin.castAdd (u+p) j))) (.work parseLead) id
      (by simp [parseLead]))
    (fun j => Gate.binary (.inr (.inr (Fin.natAdd 1 j))) (.work parseLead)
      (.work (.inr (.inl (.inr (.inr (Fin.natAdd 1 j))))))
      (fun ok bit => if ok then bit else home j) (by simp [parseLead]) (by simp)) i

/-- One local bit gate per ingress instruction, with no clean-bank assumption. -/
def parseGate (home : Word (u+p)) :
    Ingress.Gate u p q → Gate (Fin (u+1+(p+q))) (ParseRail u p q)
  | .test g => ((selectGate (zero _) g).link (parseTestLink u p q)).mount (left _ _ _)
  | .copy g => ((emitGate g).link (parseEmitLink u p q)).mount (parseEmitPlace u p q)
  | .choose i => parseChoose home i

private theorem parseChoose_act (home : Word (u+p)) (x : Word (u+1+(p+q)))
    (i : Fin (1+(u+p))) (a : Selector.Label (p+q) 0) (b : Emit.Label u p)
    (t : Word (1+(u+p))) :
    (parseChoose home i).act x (parseBank u p q (a,b,t)) =
      parseBank u p q (a,b,Ingress.put i home b.2.2 t) := by
  induction i using Fin.addCases with
  | left j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [parseChoose, Fin.addCases_left, Gate.unary_act]
    let k := Fin.castAdd (u+p) (0 : Fin 1)
    change Function.update (glue (selectBank (p+q) 0 a) (glue (emitBank u p b) t))
      (.inr (.inr k)) (t k ^^ b.2.2 k) =
        glue (selectBank (p+q) 0 a) (glue (emitBank u p b) (Ingress.put k home b.2.2 t))
    rw [glue_update_right, glue_update_right, Ingress.put, Ingress.fallback_lead]
  | right j =>
    rw [parseChoose, Fin.addCases_right, Gate.binary_act]
    let k := Fin.natAdd 1 j
    change Function.update (glue (selectBank (p+q) 0 a) (glue (emitBank u p b) t))
      (.inr (.inr k)) (t k ^^ (if b.2.2 (Fin.castAdd (u+p) (0 : Fin 1)) then b.2.2 k else home j)) =
        glue (selectBank (p+q) 0 a) (glue (emitBank u p b) (Ingress.put k home b.2.2 t))
    rw [glue_update_right, glue_update_right, Ingress.put, Ingress.fallback_bit]

theorem parse_act (home : Word (u+p)) (x : Word (u+1+(p+q)))
    (g : Ingress.Gate u p q) (z : Ingress.Bank u p q) :
    (parseGate home g).act x (parseBank u p q z) =
      parseBank u p q (g.act (Ingress.fields u p q x) home z) := by
  rcases z with ⟨a,b,t⟩
  cases g with
  | test g =>
    rw [parseGate]
    exact ((left_fits x (glue (emitBank u p b) t)).act _ (selectBank (p+q) 0 a)).trans
      (congrArg (fun w => glue w (glue (emitBank u p b) t)) (by
        rw [Gate.link_act, parseTestLink_read]
        exact select_act (zero _) (Ingress.fields u p q x).probe g a))
  | copy g =>
    rw [parseGate]
    exact ((parseEmitPlace_fits x a t).act _ (emitBank u p b)).trans
      (congrArg (fun w => glue (selectBank (p+q) 0 a) (glue w t)) (by
        rw [Gate.link_act, parseEmitLink_read]
        exact emit_act ((Ingress.fields u p q x).input a.1.2) g b))
  | choose i => exact parseChoose_act home x i a b t

end PathPrinting.Physical.LocalBit
