module

public import PathPrinting.ShotTables

@[expose] public section
namespace PathPrinting.Electrical.Board
open Balls.Table Spool

variable {V I : Type} {D : SimpleGraph V} {n K m : ℕ}

/-- Retain occurrences by index in the ranked table, without decoding a list. -/
def panel (d : Fin n → Option (Stamped D I)) (k : ℕ)
    (z : Fin n → Fin (K+1)) : Voters D I n K :=
  let v := fun i => (d i).map Prod.fst
  let key := fun i => if h : i < n then (z ⟨i,h⟩).val else K
  let t := orderBook (batchStream v) n fun i j => decide (key j ≤ key i)
  match pickSlot k t with
  | none => (fun _ => none, 0)
  | some j => (fun i => if hasSlot k t i then d i else none, capNat (K+2) (key j+2))

theorem panel_eq (d : Fin n → Option (Stamped D I)) (k : ℕ)
    (z : Fin n → Fin (K+1)) :
    panel d k z = voters K (d,keepKeys (fun i => (d i).map Prod.fst) k z) := by
  simp only [panel, pickSlot_order, keepKeys, keep, pick, voters]
  cases k with
  | zero => simp
  | succ k =>
    let key := fun i => if h : i < n then (z ⟨i,h⟩).val else K
    let cmp := fun i j => decide (key j ≤ key i)
    let ω := batchStream (fun i => (d i).map Prod.fst)
    cases h : (sort cmp (indices ω n)).1[k]? with
    | none =>
      simp only [ω, cmp, key] at h
      simp [h]
    | some j =>
      simp only [ω, cmp, key] at h
      simp only [h, Option.map_some]
      apply Prod.ext
      · funext i
        simp only [hasSlot_order]
      · rfl

theorem panel_counts (d : Fin n → Option (Stamped D I)) (k : ℕ)
    (z : Fin n → Fin (K+1) → Fin (m+1)) :
    panel d k (fun i => keyOf (z i)) =
      voters K (d,retainCounts (fun i => (d i).map Prod.fst) k z) := by
  rw [panel_eq, keepKeys_eq]

end PathPrinting.Electrical.Board
