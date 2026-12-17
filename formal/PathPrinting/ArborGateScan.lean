module

public import PathPrinting.ArborGateJoint

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {u p : ℕ}

/-- The row flags double as the priority mask; only the target and carry
are stored outside the request and reply rows. -/
abbrev ScanRail (u p : ℕ) := ScanRowsRail u p ⊕ Fin (1+p) ⊕ Fin (2^p+1)

def scanBank (u p : ℕ) : Reciprocal.JoinLabel u p ≃ Bits (ScanRail u p) :=
  join (scanRowsBank u p) (join (Equiv.refl _) (Equiv.refl _))

def scanPriorityGate : Priority.Gate p → Gate (ScanIn u p) (ScanRail u p)
  | .step i =>
    Gate.binary (.inr (.inr i.succ)) (.work (.inr (.inr i.castSucc)))
      (.work (.inl (i,.inr (.inr (.inr ()))))) (fun s m => s || m)
      (by
        intro e
        have h := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj (Source.work.inj e)))
        simp at h)
      (by simp)
  | .emit i j bit =>
    Gate.binary (.inr (.inl j)) (.work (.inr (.inr i.castSucc)))
      (.work (.inl (i,.inr (.inr (.inr ()))))) (fun s m => (!s && m) && bit)
      (by simp) (by simp)

theorem scanPriority_act (x : Bits (ScanIn u p)) (g : Priority.Gate p)
    (z : Reciprocal.JoinLabel u p) :
    (scanPriorityGate g).act x (scanBank _ _ z) =
      scanBank _ _ (Reciprocal.priorityRun [g] z) := by
  obtain ⟨r,t,s⟩ := z
  cases g <;> rw [scanPriorityGate, Gate.binary_act] <;>
    simp only [scanBank, join, Equiv.coe_fn_mk, Equiv.refl_apply,
      glue_update_right, glue_update_left] <;> rfl

def scanGate : Reciprocal.ScanGate u p → Gate (ScanIn u p) (ScanRail u p)
  | .inl g => (scanPopGate g).mount (left _ _ _)
  | .inr (.inl g) => (scanSwitchGate g).mount (left _ _ _)
  | .inr (.inr g) => scanPriorityGate g

theorem scan_act (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (g : Reciprocal.ScanGate u p) (z : Reciprocal.JoinLabel u p) :
    (scanGate g).act (scanIn w y) (scanBank _ _ z) =
      scanBank _ _ (Reciprocal.scanAct w y g z) := by
  obtain ⟨r,t,s⟩ := z
  rcases g with g | g | g
  · exact ((left_fits (scanIn w y) (glue t s)).act (scanPopGate g)
      (scanRowsBank _ _ r)).trans
      (congrArg (fun v => glue v (glue t s)) (scanPop_act w y g r))
  · exact ((left_fits (scanIn w y) (glue t s)).act (scanSwitchGate g)
      (scanRowsBank _ _ r)).trans
      (congrArg (fun v => glue v (glue t s)) (scanSwitch_act (scanIn w y) g r))
  · exact scanPriority_act (scanIn w y) g (r,t,s)

end PathPrinting.Physical.LocalBit
