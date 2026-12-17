module

public import PathPrinting.ArborHistory
public import PathPrinting.PriceExponent

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {A : Type} [DecidableEq A] {s t : Fin n}
  {G : SimpleGraph (Fin n)} {P : Ports G (Nat.clog 2 D)}

/-- Script and weighted costs at the same time and on the same history.
`Q.localOp` is a tariff per whole local operation, not a gate count. -/
def Within (a l : ℕ) (Q : Tariff) (time : ℝ) (y : Journal n) : Prop :=
  (y.2.1.1:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*time ∧
  (y.2.1.2:ℝ) ≤ ((12*(l+1)+4:ℕ):ℝ)*time ∧
  (Book.total Q (population n) a y.1.2.length y.2:ℝ) ≤
    ((Q.rate (digits n) l+4:ℕ):ℝ)*time + overhead (population n) a

/-- A prefix of some unrestricted stream, which may itself be faulty.
The cap is inclusive. -/
def Retained (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D K M : ℕ)
    (y : Journal n × ℕ) : Prop :=
  let e := tapeLayouts (population n) (Line.positive ha)
  let cap := deadline (population n) K M
  ∃ z ∈ (onlineLaw hr a (seats n D) (vertexLabels (Fin n)) e.1 e.2).support,
    y.1.1.2 <+: z.1 ∧
    (if z.2 ≤ cap then (y.1.1,y.2) = ((some true,z.1),z.2)
     else y.1.1.1 = none ∧ y.2 = cap)

structure Priced (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Journal n)) : Prop where
  law : p.send Prod.fst = streamProgram hr a (seats n D) K M
  support : ∀ y ∈ p.support,
    Book.Fits (population n) a l y.2 y.1.1.2.length y.1.2 ∧
    y.2 ≤ deadline (population n) K M ∧
    Retained hr ha D K M y ∧
    (y.2:ℝ) ≤ cap + 1 ∧ ∀ Q, Within a l Q (cap + 1) y.1
  success : G.dist s t ≤ K →
    p.Meets (fun y => Printed G s t y.1 ∧ ∀ Q, Within a l Q (price (G.dist s t)) y)
      (price (G.dist s t)) δ

theorem deadline_le (n D K : ℕ) (hn : 1 ≤ Nat.clog 2 n) :
    (deadline n K (2*D*n):ℝ) ≤ slotPrice n D K + 1 := by
  rw [deadline_eq,slotPrice,show 2*(D:ℝ)*K*n = (K:ℝ)*((2*D*n:ℕ):ℝ) by push_cast; ring]
  exact powerCutoff_le n K _ hn

variable (hr : G.Reachable s t) (hne : s ≠ t)
    (ha : a+22 ≤ digits n) (hd : 0 < D) (hD : D ≤ population n) (hp : ∀ v, ports G v ≤ D)
    {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r} (ho : B.Supplies O P)
    (m : Scratch (digits n)) (h : Powered s t ha B O m hne) {K M : ℕ}
    {δ : ℝ} (he : 1/(population n:ℝ)^a ≤ δ)

include hd hD hp ho he

theorem priced_of {price : ℕ → ℝ} {cap : ℝ}
    (hc : (deadline (population n) K M:ℝ) ≤ cap+1)
    (hg : G.dist s t ≤ K → (streamProgram hr a (seats n D) K M).Meets
      (Printed G s t) (price (G.dist s t)) (1/(population n:ℝ)^a)) :
    Priced hr ha D l K M price cap δ (print s t ha B O m hne h K M) := by
  have hl := print_law s t ha B O m hne h hd hD hp ho hr K M
  have hb := print_bounds s t ha B O m hne h hd hD hp ho hr K M
  refine ⟨hl,?_,?_⟩
  · intro y hy
    obtain ⟨hf,hw⟩ := hb y hy
    have ht := (Nat.cast_le.mpr hw).trans hc
    refine ⟨hf,hw,?_,ht,fun Q => hf.at_price Q ht⟩
    have hm : (y.1.1,y.2) ∈ (streamProgram hr a (seats n D) K M).support := by
      rw [← hl]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
    simp only [Retained,deadline_eq]
    exact stream_prefix hr a (seats n D) K _ ha _ hm
  · intro hK
    have hg' := hg hK
    rw [← hl,Paid.meets_send_iff] at hg'
    refine le_trans (Confidence.miss_support ?_) (hg'.trans he)
    rintro y hy ⟨hp',ht⟩
    exact ⟨⟨hp',fun Q => (hb y hy).1.at_price Q ht⟩,ht⟩

theorem print_priced (hG : G.IsAcyclic) (hk : K ≤ population n) :
    Priced hr ha D l K (2*D*population n) (slotPrice (population n) D)
      (slotPrice (population n) D K) δ (print s t ha B O m hne h K (2*D*population n)) :=
  priced_of hr hne ha hd hD hp ho m h he
    (deadline_le (population n) D K (by change 1 ≤ digits n; omega))
    (fun hK => (stream_slots hG hr hne D hd hD hp a ha hK hk).2.1)

/-- Actual source-component volume on the good event, supplied mass
on all runs. The gate is on each request; clocks still use the public
total capacity. Only common padded capacities are implemented here. -/
theorem volume_priced (hG : G.IsAcyclic) (hk : K ≤ population n)
    (hm : Terminal.volume G s (seats n D) ≤ M) (hM : M ≤ 2*(population n)^2) :
    let N := population n
    let W := Terminal.volume G s (seats n D)
    Priced hr ha D l K M (fun d => powerRate N * Real.sqrt ((d:ℝ)*W))
      (logPrice N * Real.sqrt ((K:ℝ)*M)) δ (print s t ha B O m hne h K M) := by
  obtain ⟨hl,hu⟩ := slotCapacity_bounds hd
  have hw : ∑ v, seats n D v ≤ 2*(population n)^2 := by
    simp only [seats,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    rw [sq,mul_comm (Fintype.card (Fin n)),← mul_assoc]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.mul_le_mul_left 2 hD))
  refine priced_of hr hne ha hd hD hp ho m h he ?_ (fun hK =>
    (stream_power hG hr hne (seats n D) (fun _ => hd.trans_le hl)
      (fun v => (hp v).trans hl) hw a ha hK hk hm hM).2.2)
  rw [deadline_eq]
  exact powerCutoff_le _ _ _ (by change 1 ≤ digits n; omega)

end PathPrinting.Forest.Arbor
