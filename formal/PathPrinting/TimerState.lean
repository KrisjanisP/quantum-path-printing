module

public import PathPrinting.TimerCode
public import PathPrinting.SharedRack

@[expose] public section
namespace PathPrinting.Timer.Chip
open Bits

variable {d w t e m b : ℕ} {a : Memory d (w+1)}

abbrev Stack := ℕ → ℕ × Bool
def cons (e : ℕ) (u : Bool) (r : Stack) : Stack
  | 0 => (e,u)
  | j+1 => r j

/-- `arg`, `bit`, `room`, unused saved cells and the other bank may
vary. The live file has the canonical flag encoding and zero tail.
The stack is proof data. Only `a` passes between events. -/
def Holds (a : Memory d (w+1)) (t e b : ℕ) (r : Stack) :=
  ∃ s : File d (w+1), live a = pattern s ∧ s.now.toNat = t ∧ s.limit.toNat = e ∧
    ∀ j : Fin (d+1), j.val < b → ((s.saved j).1.toNat,(s.saved j).2) = r j.val

def start (d w m : ℕ) : Block (slots d) (w+1) :=
  bootBlock (pattern (d := d) ⟨0,false,0,0,BitVec.ofNat (w+1) m,fun _ => (0,false)⟩)

theorem start_cost (m : ℕ) (a : Memory d (w+1)) :
    (start d w m).cost a = lineSize d (w+1) := bootBlock_cost _ _

theorem start_holds (hm : m < 2^w) (a : Memory d (w+1)) :
    Holds ((start d w m).fire a) 0 m 0 (fun _ => (0,false)) := by
  refine ⟨_,bootBlock_live _ _,rfl,?_,fun j h => by omega⟩
  exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by rw [pow_succ]; omega))

/-- At most m+1 even if the request or the child's cap is much larger.
The extra bit covers the sentinel and the untruncated sum 2m+1. -/
def immediate (w m k : ℕ) : BitVec (w+1) :=
  BitVec.ofNat _ (Registers.operand m k).val

theorem immediate_val (hm : m < 2^w) (k : ℕ) :
    (immediate w m k).toNat = min k (m+1) := by
  rw [immediate,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  · rfl
  · rw [pow_succ]; simp only [Registers.operand]; omega

theorem clipped (hm : m < 2^w) (s : File d (w+1)) (ht : s.now.toNat = t)
    (he : s.limit.toNat = e) (h : t ≤ e) (hl : e ≤ m) (k : ℕ) :
    let f := {s with arg := immediate w m k}
    f.fits = decide (t+k ≤ e) ∧ f.stop.toNat = min (t+k) e ∧
      (f.limit-f.now).toNat = e-t := by
  have hr : (s.now+immediate w m k).toNat = t+min k (m+1) := by
    rw [BitVec.toNat_add,ht,immediate_val hm,Nat.mod_eq_of_lt]
    rw [pow_succ]
    omega
  have hb : (s.now+immediate w m k).ule s.limit = decide (t+k ≤ e) := by
    rw [BitVec.ule_eq_decide,he,hr]
    congr 1
    exact propext (by omega)
  refine ⟨hb,?_,?_⟩
  · simp only [File.stop,File.fits,File.reach,hb,decide_eq_true_eq]
    split <;> omega
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by dsimp; omega))]
    dsimp
    omega

end PathPrinting.Timer.Chip
