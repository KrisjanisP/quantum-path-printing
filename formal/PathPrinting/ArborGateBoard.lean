module

public import PathPrinting.ArborGateSource
public import PathPrinting.ArborGateScan

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

variable {u p : ℕ}

abbrev BoardRail (u p : ℕ) := ScanRail u p ⊕ EmitRail u p

def boardBank (u p : ℕ) : Emit.Board u p ≃ Bits (BoardRail u p) :=
  join (scanBank u p) (emitBank u p)

/-- The scan uses the request vertex (with a true flag) and the raw reverse rows. -/
def listScanLink : ScanIn u p → Link (ChipIn u p (1+u) (2^p))
  | .inl j => Fin.addCases (fun _ => .const true)
      (fun i => .bit (.inl (packetVertex p i))) j
  | .inr ij => .bit (.inr (.inr ij))

private theorem listScanLinked (w : Word (1+(u+p))) (ys : Replies (1+u) (2^p)) :
    linked listScanLink (chipIn w ys) =
      scanIn (flagged (indexLabel (u := u) le_rfl)
        (some (Ingress.rawRequest (u := u) (p := p) w).1)) ys.2 := by
  funext j
  rcases j with j | ij
  · induction j using Fin.addCases with
    | left j =>
      change (Fin.addCases _ _ (Fin.castAdd u j) : Link (ChipIn u p (1+u) (2^p))).read
        (chipIn w ys) = Fin.append (fun _ : Fin 1 => true) _ (Fin.castAdd u j)
      rw [Fin.addCases_left, Link.read_const, Fin.append_left]
    | right i =>
      change (Fin.addCases _ _ (Fin.natAdd 1 i) : Link (ChipIn u p (1+u) (2^p))).read
        (chipIn w ys) = Fin.append (fun _ : Fin 1 => true) _ (Fin.natAdd 1 i)
      rw [Fin.addCases_right, Link.read_bit, Fin.append_right]
      exact (Emit.fromSlot_vertex_bit w i).symm
  · exact Link.read_bit _ _

/-- Emit reads the lead reply and borrows just the priority target from the scan bank. -/
def listEmitView : EmitIn u p → Source (ChipIn u p (1+u) (2^p)) (BoardRail u p)
  | .inl i => .input (.inr (.inl (Fin.natAdd 1 i)))
  | .inr (.inl ()) => .input (.inr (.inl (Fin.castAdd u (0 : Fin 1))))
  | .inr (.inr (.inl ())) => .work (.inl (.inr (.inl (Fin.castAdd p (0 : Fin 1)))))
  | .inr (.inr (.inr i)) => .work (.inl (.inr (.inl (Fin.natAdd 1 i))))

def listEmitPlace (u p : ℕ) :
    Place (EmitIn u p) (EmitRail u p) (ChipIn u p (1+u) (2^p)) (BoardRail u p) :=
  ⟨Sum.inr, Sum.inr_injective, listEmitView, by
    rintro (i | (⟨⟩ | (⟨⟩ | i))) j <;> simp [listEmitView]⟩

private theorem listEmitPlace_fits (w : Word (1+(u+p))) (ys : Replies (1+u) (2^p))
    (a : Reciprocal.JoinLabel u p) :
    (listEmitPlace u p).Fits (emitIn (Emit.fromList ys.1 a.2.1))
      (chipIn w ys) (fun z => glue (scanBank u p a) z) := by
  refine ⟨?_, fun _ _ => rfl, ?_⟩
  · rintro (i | (⟨⟩ | (⟨⟩ | i))) z
    · exact (Selector.candidate_bit ys.1 i).symm
    · exact (Selector.flag_bit ys.1).symm
    · exact (Selector.flag_bit a.2.1).symm
    · exact (Selector.candidate_bit a.2.1 i).symm
  · rintro z z' (j | j) h
    · rfl
    · exact (h j rfl).elim

def listGate : Emit.Stroke u p → Gate (ChipIn u p (1+u) (2^p)) (BoardRail u p)
  | .inl g => ((scanGate g).link listScanLink).mount (left _ _ _)
  | .inr g => (emitGate g).mount (listEmitPlace u p)

theorem listGate_act (w : Word (1+(u+p))) (ys : Replies (1+u) (2^p))
    (g : Emit.Stroke u p) (z : Emit.Board u p) :
    (listGate g).act (chipIn w ys) (boardBank u p z) =
      boardBank u p (Emit.step le_rfl (Ingress.rawRequest w) ys g z) := by
  obtain ⟨a,b⟩ := z
  rcases g with g | g
  · refine ((left_fits (chipIn w ys) (emitBank u p b)).act
      ((scanGate g).link listScanLink) (scanBank u p a)).trans ?_
    apply congrArg (fun t => glue t (emitBank u p b))
    rw [Gate.link_act, listScanLinked]
    exact scan_act _ _ g a
  · exact ((listEmitPlace_fits w ys a).act (emitGate g) (emitBank u p b)).trans
      (congrArg (fun t => glue (scanBank u p a) t) (emit_act _ g b))

end PathPrinting.Physical.LocalBit
