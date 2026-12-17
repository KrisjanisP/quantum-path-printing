module

public import PathPrinting.TimerTicks
public import PathPrinting.SharedSpace

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid Timer.Chip Ten

abbrev chipDepth (R : Rules) (n : ℕ) := frameFactor R * size n
abbrev chipWidth (n : ℕ) := 830*size n+1
abbrev Circuits (R : Rules) (n : ℕ) := Design (chipDepth R n) (chipWidth n)
abbrev Scratch (R : Rules) (n : ℕ) := Memory (chipDepth R n) (chipWidth n)

def startup (R : Rules) (n : ℕ) := lineSize (chipDepth R n) (chipWidth n)
def perEvent (R : Rules) (n : ℕ) := rate (chipDepth R n) (chipWidth n)
def serialCap (R : Rules) (n t : ℕ) := startup R n + (perEvent R n + (1+4*perEvent R n)*t)
def serialPrice (R : Rules) (n : ℕ) (T : ℝ) :=
  startup R n + ((perEvent R n : ℝ) + (1+4*(perEvent R n : ℝ))*T)

def circuits (R : Rules) (n : ℕ) : Circuits R n :=
  Timer.Chip.compile _ (Nat.succ_pos _)

namespace Spool
variable {V I : Type} {R : Rules} {g n K : ℕ} {β α M : ℝ}

/-- Sum Boolean timer writes, scheduled turns and unit requests.
The padded debit remains observable in `wiredLog` for the proof. -/
def totalWrites (p : Observer.Log ((Option Bool × List V) × ℕ)) : Paid (Option Bool × List V) :=
  p.map fun z => (z.1.1.1,z.1.1.2 + (z.1.2.1+z.1.2.2))

variable [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
  (q : Circuits R n) (S : Socket G I) (c : V → ℕ) (h : Public R g n β α)
  (s t : V) (a : Fetch V I)

def serial (K : ℕ) (M : ℝ) (x : Scratch R n) :=
  totalWrites (wiredLog q (agenda S c h s t a) (Mounted.observer S c) (timer R g n K M) x)

theorem serial_eq (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    serial q S c h s t a K M x =
      (counted (perEvent R n) (journal S c h s t a K M)).map fun z => (z.1,startup R n+z.2) := by
  have ht : timer R g n K M < 2^(830*size n) := h.timer_bound hk hm
  rw [serial,totalWrites,wiredLog_eq q _ _ h.frame_depth ht,
    counted,journal,PMF.map_comp,PMF.map_comp]
  congr 1
  funext z
  simp only [Function.comp_apply,billed,perEvent,startup,Nat.add_assoc]
  rw [Nat.add_comm (rate _ _ * _),Nat.add_assoc z.1.2.2.1]

theorem serial_hard (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    Bound (serial q S c h s t a K M x) (serialCap R n (ceiling n K M)) := by
  rw [serial_eq _ _ _ _ _ _ _ hk hm]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact Nat.add_le_add_left ((journal_bound S c h s t a K M).hard _ y hy) _

theorem serial_success (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n)
    {T δ : ℝ} (hp : Meets (journal S c h s t a K M)
      (fun z => Forest.Printed G s t z.1) T δ) :
    Meets (serial q S c h s t a K M x) (Forest.Printed G s t) (serialPrice R n T) δ := by
  have hr := (journal_bound S c h s t a K M).reprice (perEvent R n) hp
  rw [serial_eq _ _ _ _ _ _ _ hk hm]
  unfold Meets Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  refine le_trans (Confidence.miss_mono ?_) hr
  intro z hz
  refine ⟨hz.1,?_⟩
  change ((startup R n + z.2 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  exact add_le_add_right hz.2 _

end Spool
end PathPrinting.Electrical
