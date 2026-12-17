module

public import PathPrinting.TypedPrice
public import PathPrinting.TypedBill

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid Ten

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
  {R : Rules} {g n K l : ℕ} {β α M : ℝ} (q : Circuits R n) {S : Socket G I}
  {c : V → ℕ} (h : Public R g n β α) (s t : V) (a : Fetch V I)
  (k : DriverKit (stock S c (box R n)) (Mounted.observer S c) l)

theorem audit_bound (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    Account l R n (ceiling n K M) (auditRun q h s t a k K M x) := by
  intro z hz
  refine ⟨k.sound _ z hz,?_⟩
  have hh := audit_eq q h s t a k hk hm x
  have hy : ((z.1.1,z.1.2.turns,z.1.2.units),z.2) ∈
      ((journal S c h s t a K M).map (billed (startup R n) (perEvent R n))).support := by
    rw [← hh]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
  obtain ⟨y,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  obtain ⟨hw,ht,hb⟩ := journal_bound S c h s t a K M y hy
  simp only [billed,Prod.mk.injEq] at he
  rw [he.1.2] at ht
  rw [← he.2,← he.1.1]
  exact ⟨ht,hb,Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _⟩

/-- External log for a single execution. The budget limits logical
debit. Repricing preserves the joint event, including the output. -/
structure Tracked (G : SimpleGraph V) (s t : V) (R : Rules) (n l K : ℕ) (M W β α : ℝ)
    (p : RawLog V) : Prop where
  account : Account l R n (ceiling n K M) p
  hard : Bound (spent p) (hardPrice l R n (ceiling n K M))
  success : ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
    w.length = G.dist s t ∧ Meets p (fun z => Forest.Printed G s t z.1.1)
      (successPrice n (G.dist s t) W) ((n:ℝ)^(-α)) ∧
      Meets (spent p) (Forest.Printed G s t)
        (paidPrice l R n (successPrice n (G.dist s t) W)) ((n:ℝ)^(-α))

theorem tracked (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) {W : ℝ}
    (hs : ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
      w.length = G.dist s t ∧ Meets (journal S c h s t a K M)
        (fun z => Forest.Printed G s t z.1) (successPrice n (G.dist s t) W) ((n:ℝ)^(-α))) :
    Tracked G s t R n l K M W β α (auditRun q h s t a k K M x) := by
  have hcost := audit_bound q h s t a k hk hm x
  refine ⟨hcost,hcost.hard,?_⟩
  intro w hp hd
  obtain ⟨he,hp⟩ := hs w hp hd
  have hr := audit_success q h s t a k hk hm x hp
  exact ⟨he,hr,hcost.success hr⟩

end PathPrinting.Electrical.Spool
