module

public import PathPrinting.TriadCounter
public import PathPrinting.TriadBirth

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin

variable {k h d l n q : ℕ}

abbrev Layers (k h d l : ℕ) := Fin l → Script k (3*h) d

def scan (p : Layers k h d l) : (m : ℕ) → m ≤ l → List (Tick k h d)
  | 0, _ => []
  | i+1, hi => scan p i (by omega) ++ tally (p ⟨i,hi⟩)

theorem scan_run (v : Names h) (p : Layers k h d l) (f : Fin l → Bool)
    (hp : ∀ j, execute (p j) (taps v) (0,0,0,0,0,0) = (0,0,0,0,0,digit (f j)))
    (m : ℕ) (hm : m ≤ l) :
    sweep Tick.act v (scan p m hm) (clean 0) = clean (BitVec.ofNat h (total f m hm)) := by
  induction m with
  | zero => rfl
  | succ i ih =>
    rw [scan,sweep_append,ih,tally_run _ _ _ (hp ⟨i,hm⟩),total,BitVec.ofNat_add]

theorem scan_length (p : Layers k h d l) (hp : ∀ j, (p j).length ≤ q)
    (m : ℕ) (hm : m ≤ l) :
    (scan p m hm).length ≤ m*(2*q+3*h) := by
  induction m with
  | zero => simp [scan]
  | succ i ih =>
    rw [scan,List.length_append,tally_length,Nat.succ_mul i]
    exact Nat.add_le_add (ih _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hp _)) _)

abbrev Front (k h d : ℕ) := Sample k h d × Hear h

def dark : Front k h d := (clean 0,quiet false)

inductive Probe (k h d : ℕ)
  | count (g : Tick k h d)
  | check (g : Ripple.Gate h)
  | set

def Probe.act (v : Names h) : Probe k h d → Front k h d → Front k h d
  | .count g, (s,t) => (g.act v s,t)
  | .check g, (s,t) => (s,listen s.2.1.toFin g t)
  | .set, (s,u,b) => (s,u,!b)

theorem Probe.inv (v : Names h) (g : Probe k h d) : Function.Involutive (g.act v) := by
  rintro ⟨s,t⟩
  cases g with
  | count g => exact congrArg (fun z => (z,t)) (Tick.inv v g s)
  | check g => exact congrArg (Prod.mk s) (listen_inv _ g t)
  | set => simp [act]

/-- For a cut beyond the whole tape even the all-false sentinel is
strictly below the cut. In range, test for a nonzero prefix count. -/
def earlier (p : Layers k h d l) (m : ℕ) : List (Probe k h d) :=
  if hm : m ≤ l then (scan p m hm).map Probe.count ++
    (Ripple.program h Ripple.nonzero).map Probe.check
  else [.set]

theorem earlier_length (p : Layers k h d l) (hp : ∀ j, (p j).length ≤ q) (m : ℕ) :
    (earlier p m).length ≤ l*(2*q+3*h)+(2*h+1) := by
  rw [earlier]
  split
  · rename_i hm
    rw [List.length_append,List.length_map,List.length_map,Ripple.program_length]
    exact Nat.add_le_add_right ((scan_length p hp m hm).trans (Nat.mul_le_mul_right _ hm)) _
  · rw [List.length_singleton]
    omega

theorem check_run (v : Names h) (s : Sample k h d) :
    sweep Probe.act v ((Ripple.program h Ripple.nonzero).map Probe.check) (s,quiet false) =
      (s,quiet (decide (s.2.1.toFin ≠ 0))) := by
  have hr : sweep listen s.2.1.toFin (Ripple.program h Ripple.nonzero) (quiet false) =
      quiet (decide (s.2.1.toFin ≠ 0)) := by
    rw [listen_run]
    change (Ripple.Code.run _ (Ripple.blank _ false)).2 = _
    rw [Ripple.nonzero_run,Bool.false_xor]
    rfl
  exact (sweep_map Probe.act v Probe.check (listen s.2.1.toFin) (Prod.mk s)
    (fun _ _ => rfl) _ (quiet false)).trans (congrArg (Prod.mk s) hr)

theorem earlier_run {Ω I : Type} (b : Ω → I → Bool) (z : Fin l → Ω) (i : I)
    (v : Names h) (p : Layers k h d l)
    (hp : ∀ j, execute (p j) (taps v) (0,0,0,0,0,0) = (0,0,0,0,0,digit (b (z j) i)))
    (hl : l < 2^h) (m : ℕ) :
    (sweep Probe.act v (earlier p m) dark).2.2 = decide (birth b z i < m) := by
  rw [earlier]
  split
  · rename_i hm
    have hs : sweep Probe.act v ((scan p m hm).map Probe.count) dark =
        (clean (BitVec.ofNat h (total (fun j => b (z j) i) m hm)),quiet false) :=
      (sweep_map Probe.act v Probe.count (Tick.act v) (fun s => (s,quiet false))
        (fun _ _ => rfl) _ (clean 0)).trans
          (congrArg (fun s => (s,quiet false)) (scan_run v p _ hp m hm))
    rw [sweep_append,hs,check_run]
    exact Bool.decide_congr (total_bits b z i m hm hl)
  · rename_i hm
    rw [decide_eq_true ((birth_le b z i).trans_lt (by omega))]
    rfl

end PathPrinting.Blocks.Triad
