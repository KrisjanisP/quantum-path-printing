module

public import PathPrinting.CutSchedule

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Spool Ten Paid

variable {V : Type} {R : Rules} {n cap u p r l : ℕ} {v : Paid (Entry V)}

/-- Script price, wired comparison bill, and a forward and reverse
filter allowance per copy site. This is a projection of the ledger;
the logical debit continues to govern interrupts. -/
def total (u : ℕ) (e : Entry V) := amount e.1 + (e.2.map (localCost u)).sum

def receipt (u : ℕ) (v : Paid (Entry V)) : Paid (RawOutput V) :=
  v.map fun z => (z.1.1.1.1,total u z.1)

def limit (l u : ℕ) (R : Rules) (n w : ℕ) :=
  hardPrice l R n w + extra (box R n) u * w

def price (l u : ℕ) (R : Rules) (n : ℕ) (T : ℝ) :=
  paidPrice l R n T + (extra (box R n) u : ℝ)*T

structure Itemized (l u p r : ℕ) (R : Rules) (n cap : ℕ) (v : Paid (Entry V)) : Prop where
  base : Account l R n cap (v.send Prod.fst)
  trace : ∀ z ∈ v.support, Audited (box R n) u p r l z.1 z.2

namespace Itemized
variable (f : Itemized l u p r R n cap v)

theorem project {z : Entry V × ℕ} (hz : z ∈ v.support) :
    (z.1.1,z.2) ∈ (v.send Prod.fst).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩

include f

theorem cost : ∀ z ∈ v.support, z.2 ≤ cap ∧ total u z.1 ≤ limit l u R n z.2 := by
  intro z hz
  have hr := project hz
  exact ⟨(f.base _ hr).2.2.1,Nat.add_le_add (f.base.cost _ hr) (f.trace z hz).2.2.2⟩

theorem hard : Bound (receipt u v) (limit l u R n cap) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨hc,hm⟩ := f.cost y hy
  refine hm.trans ?_
  unfold limit hardPrice
  gcongr

theorem actual {T : ℝ} : ∀ z ∈ v.support, (z.2 : ℝ) ≤ T →
    (total u z.1 : ℝ) ≤ price l u R n T := by
  intro z hz ht
  rw [total,Nat.cast_add,price]
  refine add_le_add (f.base.actual _ (project hz) ht) ?_
  have he : ((z.1.2.map (localCost u)).sum : ℝ) ≤ (extra (box R n) u : ℝ)*z.2 := by
    exact_mod_cast (f.trace z hz).2.2.2
  exact he.trans (by gcongr)

/-- Output, debit, exact meter reconstruction and the augmented price
hold on the same histories. Erasing the log preserves the old run. -/
theorem joint {P : RawOutput V → Prop} {T δ : ℝ}
    (hs : Meets (v.send Prod.fst) (fun y => P y.1.1) T δ) :
    Meets v (fun e => P e.1.1.1 ∧ e.1.2 = replay l e.2 ∧ Sized (box R n) u p r l e.2 ∧
      (total u e : ℝ) ≤ price l u R n T) T δ := by
  rw [meets_send_iff] at hs
  refine (Confidence.miss_support ?_).trans hs
  intro z hz hok
  obtain ⟨he,_,hf,_⟩ := f.trace z hz
  exact ⟨⟨hok.1,he,hf,f.actual z hz hok.2⟩,hok.2⟩

theorem success {P : RawOutput V → Prop} {T δ : ℝ}
    (hs : Meets (v.send Prod.fst) (fun y => P y.1.1) T δ) :
    Meets (receipt u v) P (price l u R n T) δ := by
  unfold Meets receipt Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  refine (Confidence.miss_support ?_).trans (f.joint hs)
  exact fun _ _ h => ⟨h.1.1,h.1.2.2.2⟩

end Itemized

namespace Bench
open Forest
variable {A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  {g K : ℕ} {β α M : ℝ} (q : Circuits R n) (h : Public R g n β α)
  (s t : V) {a : Fetch V (Fin (2^p))}

theorem itemized (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    Itemized l u p r R n (ceiling n K M) (b.record q h s t K M x) := by
  refine ⟨?_,b.record_bound q h s t K M x⟩
  rw [record_run]
  exact b.account q h s t hk hm x

def Costed (K : ℕ) (M : ℝ) (x : Scratch R n) :=
  let W := (2:ℝ)^p*(zone G s).card
  let T := successPrice n (G.dist s t) W
  let v := b.record q h s t K M x
  v.send Prod.fst = b.run q h s t K M x ∧
  Itemized l u p r R n (ceiling n K M) v ∧
  (∀ z ∈ v.support, ∀ e ∈ z.1.2, ∃ (X : Type) (μ : PMF X)
    (op : (Menu P (box R n)).Item X μ e.1), settingOf P X μ e.1 op = e.2 ∧ b.Expansion op) ∧
  Bound (receipt u v) (limit l u R n (ceiling n K M)) ∧
  (G.dist s t ≤ K → W ≤ M → ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
    w.length = G.dist s t ∧
    Meets v (fun e => Printed G s t e.1.1.1 ∧ e.1.2 = replay l e.2 ∧
      Sized (box R n) u p r l e.2 ∧ (total u e : ℝ) ≤ price l u R n T) T ((n:ℝ)^(-α)) ∧
    Meets (receipt u v) (Printed G s t) (price l u R n T) ((n:ℝ)^(-α)))

theorem costed (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n)
    (hb : b.Budget q h s t a K M x) : b.Costed q h s t K M x := by
  have hi := b.itemized q h s t hk hm x
  have hr := b.record_run q h s t K M x
  refine ⟨hr,hi,b.record_install q h s t K M x,hi.hard,?_⟩
  intro hK hw w hp hd
  obtain ⟨he,hs,_⟩ := (hb.2.2.2 hK hw).success w hp hd
  rw [← hr] at hs
  exact ⟨he,hi.joint hs,hi.success hs⟩

end Bench
end PathPrinting.Electrical.Beam
