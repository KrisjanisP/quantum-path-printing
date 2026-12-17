module

public import PathPrinting.ArborGateBin

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {u p : ℕ}

abbrev ScanIn (u p : ℕ) := Fin (1+u) ⊕ (Fin (2^p) × Fin (1+u))

def scanIn (w : Word (1+u)) (y : Fin (2^p) → Word (1+u)) : Bits (ScanIn u p) :=
  glue w (fun t => y t.1 t.2)

abbrev ScanRowsRail (u p : ℕ) := Fin (2^p) × SwitchRail (1+u)

def scanRowsBank (u p : ℕ) : Reciprocal.Rows u p ≃ Bits (ScanRowsRail u p) :=
  rows _ (switchBank _)

private theorem scanRows_mount (x : Bits (ScanIn u p)) (i : Fin (2^p))
    (g : Gate (ScanIn u p) (SwitchRail (1+u))) (z : Reciprocal.Rows u p)
    (a : Switch.Label (1+u)) (h : g.act x (switchBank _ (z i)) = switchBank _ a) :
    (g.mount (rowPlace _ _ i)).act x (scanRowsBank u p z) =
      scanRowsBank u p (Function.update z i a) := by
  let v := fun j => switchBank (1+u) (z j)
  have e : (fun t : ScanRowsRail u p => Function.update v i (v i) t.1 t.2) =
      scanRowsBank u p z := by
    rw [Function.update_eq_self]
    rfl
  have hm := (rowPlace_fits x i v).act g (v i)
  rw [e] at hm
  refine hm.trans ?_
  funext ⟨j,k⟩
  change Function.update v i (g.act x (switchBank _ (z i))) j k =
    switchBank _ (Function.update z i a j) k
  rw [h]
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj,v]

def scanPopInput (i : Fin (2^p)) : (Fin (1+u) ⊕ Fin (1+u)) → Option (ScanIn u p)
  | .inl j => some (.inl j)
  | .inr j => some (.inr (i,j))

def scanPopGate (g : Reciprocal.PopGate u p) : Gate (ScanIn u p) (ScanRowsRail u p) :=
  ((popWireGate g.wire).mount (feed _ (scanPopInput g.row))).mount (rowPlace _ _ g.row)

theorem scanPop_act (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (g : Reciprocal.PopGate u p) (z : Reciprocal.Rows u p) :
    (scanPopGate g).act (scanIn w y) (scanRowsBank _ _ z) =
      scanRowsBank _ _ (Reciprocal.popAct w y g z) := by
  refine scanRows_mount _ _ _ _ _ ?_
  have hi : ∀ j, ((scanPopInput g.row j).map (scanIn w y)).getD false = glue w (y g.row) j := by
    rintro (j | j) <;> rfl
  exact ((feed_fits (J := SwitchRail (1+u)) _ _ _ hi).act (popWireGate g.wire)
    (switchBank _ (z g.row))).trans (popWire_act w (y g.row) g.wire (z g.row))

def scanSwitchGate (g : Reciprocal.Gate u p) : Gate (ScanIn u p) (ScanRowsRail u p) :=
  (switchGate _ (fun _ => false) g.2).mount (rowPlace _ _ g.1)

theorem scanSwitch_act (x : Bits (ScanIn u p)) (g : Reciprocal.Gate u p)
    (z : Reciprocal.Rows u p) :
    (scanSwitchGate g).act x (scanRowsBank _ _ z) =
      scanRowsBank _ _ (Reciprocal.act g z) := by
  exact scanRows_mount _ _ _ _ _ (switch_act (fun _ => false) x g.2 (z g.1))

end PathPrinting.Physical.LocalBit
