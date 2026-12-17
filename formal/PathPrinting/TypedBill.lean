module

public import PathPrinting.TypedRun
public import PathPrinting.TypedLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid Ten

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
  {R : Rules} {g n K l : ℕ} {β α M : ℝ} (q : Circuits R n) {S : Socket G I}
  {c : V → ℕ} (h : Public R g n β α) (s t : V) (a : Fetch V I)
  (k : DriverKit (stock S c (box R n)) (Mounted.observer S c) l)

/-- Every executed operation comes from the guarded queue. The invoice,
timer writes and driver meters are retained on the same histories. -/
def auditRun (K : ℕ) (M : ℝ) (x : Scratch R n) :=
  k.eval (typed q S c h s t a K M x)

theorem audit_projection (K : ℕ) (M : ℝ) (x : Scratch R n) :
    (auditRun q h s t a k K M x).map (fun z => ((z.1.1,z.1.2.turns,z.1.2.units),z.2)) =
      wiredLog q (agenda S c h s t a) (Mounted.observer S c) (timer R g n K M) x := by
  rw [auditRun,k.project,typed,erase_roll]
  rfl

theorem audit_eq (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    (auditRun q h s t a k K M x).map (fun z => ((z.1.1,z.1.2.turns,z.1.2.units),z.2)) =
      (journal S c h s t a K M).map (billed (startup R n) (perEvent R n)) := by
  have ht : timer R g n K M < 2^(830*size n) := h.timer_bound hk hm
  rw [audit_projection,wiredLog_eq q _ _ h.frame_depth ht]
  rfl

theorem audit_output (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    (auditRun q h s t a k K M x).send (fun z => z.1.1) =
      (journal S c h s t a K M).send Prod.fst := by
  have he := congrArg (fun p => p.map (fun z => (z.1.1.1,z.2))) (audit_eq q h s t a k hk hm x)
  rw [PMF.map_comp,PMF.map_comp] at he
  exact he

theorem audit_success (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n)
    {T δ : ℝ} (hs : Meets (journal S c h s t a K M)
      (fun z => Forest.Printed G s t z.1) T δ) :
    Meets (auditRun q h s t a k K M x) (fun z => Forest.Printed G s t z.1.1) T δ := by
  rw [← meets_send_iff (auditRun q h s t a k K M x) (fun z => z.1.1) (Forest.Printed G s t),
    audit_output _ _ _ _ _ _ hk hm,meets_send_iff]
  exact hs

end PathPrinting.Electrical.Spool
