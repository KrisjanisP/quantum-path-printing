module

public import PathPrinting.ArborGateLatch
public import PathPrinting.ArborRowObserve

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader.Pulse
open Bits Ripple

variable {d r l b W : ℕ} (u : Pulse d r l) (s : ClockIn b)

/-- Each phase feeds the comparator and the next phase from the same
flat vector. The first pair records a comparison bill (which reserves the
legacy transfers) and, separately, the six-bank arithmetic writes. -/
def serial : (k : ℕ) → Flat.Store (width b) →
    (Bill × ℕ) × Counts × (Ripple.Bank b k (Field d r l) → Ripple.Bank b k (Field d r l))
  | 0, _ => ((total b 0 0,0),0,id)
  | i+1, v =>
    let a := Flat.phase s i v
    let g := Flat.latched (b := b) a i
    let t := u.gatedEnter i g
    let z := serial i a
    ((gateBill g (7*width b) z.1.1,Flat.phaseWrites b i + z.1.2),
      t.1 + z.2.1,fun x => gatedLeave (fun e q => z.2.2 (t.2 x e q)))

theorem serial_bill (k : ℕ) (v : Flat.Store (width b)) :
    (u.serial s k v).1.1 = total b k (k*(7*width b)) := by
  induction k generalizing v with
  | zero => rw [Nat.zero_mul]; rfl
  | succ i ih =>
    rw [serial,gateBill_eq,ih,Flat.latched_eq,stage_bill,Nat.succ_mul i,Nat.add_comm (7*width b)]

private theorem with_prefix (k : ℕ) (v : Flat.Store (width b))
    (xs : List (ℕ × Bits.Slice b)) (c : ℕ) :
    (Flat.observeFrom s k v xs c).2.2 = c + (u.serial s k v).1.2 := by
  induction k generalizing v xs c with
  | zero => rfl
  | succ i ih => rw [Flat.observeFrom,ih,serial,Nat.add_assoc]

theorem serial_writes (k : ℕ) (v : Flat.Store (width b)) :
    (u.serial s k v).1.2 =
      ((immediate.indexed b).observe s k (Flat.liveDeck v)).2.2 := by
  rw [← Flat.observe_eq]
  change _ = (Flat.observeFrom s k v [] 0).2.2
  rw [with_prefix u,Nat.zero_add]

private theorem emitted (h : width b ≤ W) (m : Duo 7 W) (i : ℕ) :
    wordAt (view h ((((immediate.line s i).issue true).wide h).run m) false) 1 =
      threshold b i s := by
  rw [Code.wide_run]
  have hr : ((immediate.line s i).issue true).run (view h m) false =
      encode 7 [clock b,threshold b i] s := by
    have he := Line.issue_run (immediate.line s i) true (view h m)
    rw [immediate.line_eq] at he ⊢
    exact he
  rw [hr]
  exact wordAt_encode (j := 1) (by decide) (by simp) s

theorem serial_eq (k : ℕ) (v : Flat.Store (width b)) (h : width b ≤ W) (m : Duo 7 W) :
    (u.serial s k v).2 = (u.chain h (immediate.phases s k) m).2 := by
  induction k generalizing v m with
  | zero => rfl
  | succ i ih =>
    simp only [serial,immediate.phases,chain,Flat.latched_eq,Flat.output_eq,gatedLeave_eq,gatedEnter_eq,
      emitted s,ih _ ((((immediate.line s i).issue true).wide h).run m)]

theorem serial_drive (k : ℕ) (v : Flat.Store (width b)) (h : width b ≤ W) (m : Duo 7 W) :
    u.serial s k v =
      ((total b k (immediate s k).cost,((immediate.indexed b).observe s k (Flat.liveDeck v)).2.2),
        (u.drive (immediate s k) h m).2) := by
  refine Prod.ext (Prod.ext ?_ (u.serial_writes s k v)) (u.serial_eq s k v h m)
  rw [serial_bill,immediate_cost]

end PathPrinting.Physical.Reader.Pulse
