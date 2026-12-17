module

public import PathPrinting.ShotDirect
public import PathPrinting.TypedModels

@[expose] public section
noncomputable section
namespace PathPrinting

theorem GraphFlow.DeletionCount.mono {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : V} {w : G.Walk s t} {δ β : ℝ} (hd : GraphFlow.DeletionCount w β) (h : δ ≤ β) :
    GraphFlow.DeletionCount w δ := by
  intro x y v hv hl
  obtain ⟨r,hr,hc⟩ := hd v hv hl
  exact ⟨r,hr,(mul_le_mul_of_nonneg_right h hr.1.le).trans hc⟩

namespace Electrical
open Physical Ten Spool Board Beam Paid Forest

variable {R : Rules} {g n : ℕ} {δ β α : ℝ} {a : Tuning}

/-- Choose the lower density and the three integer parameters before the
input size. The controller need not be given a real encoding of β. -/
theorem Ten.rational_public (hb : 0 < β) (ha : 0 ≤ α) :
    ∃ (e g k n₀ : ℕ) (R : Rules), (1/2:ℝ)^e ≤ β ∧
      (Tuning.ofPowers e g k).Models R ∧ ∀ n ≥ n₀, Public R g n ((1/2:ℝ)^e) α := by
  obtain ⟨e,he⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (1/2:ℝ) < 1)
  have hd : 0 < (1/2:ℝ)^e := by positivity
  have hu : (1/2:ℝ)^e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨R,g,n₀,hD,h⟩ := eventually_public_start hd hu ha
  have h₀ := h n₀ le_rfl
  obtain ⟨k,hk⟩ := h₀.fixed.dyadic
  exact ⟨e,g,k,n₀,R,he.le,Tuning.ofPowers_models h₀.quota_eq h₀.dyadic hk hD,h⟩

namespace Beam.Bench

variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p l r u : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  (q : Circuits R n) (h : Public R g n δ α) (ha : a.Models R) (s t : V)
  (K : ℕ) (M : ℝ) (x : Scratch R n)

/-- Supply the rational functions to the queue before it is executed,
including every nested private writer. -/
def rational : Paid (Entry V) :=
  (b.kit (box R n)).record (settingOf P)
    (connected q (Socket.ports P) (fun _ => 2^p) h s t K M x ha.control)

theorem rational_eq :
    b.rational q h ha s t K M x = b.record q h s t K M x := by
  unfold rational record
  rw [connected_control]

/-- The promise on the caller's path still uses β. The only weakened
parameter is the density used to select the public settings. -/
def FitsLedger (β : ℝ) (v : Paid (Entry V)) :=
  let W := (2:ℝ)^p*(zone G s).card
  let T := successPrice n (G.dist s t) W
  v = b.record q h s t K M x ∧
  Itemized l u p r R n (ceiling n K M) v ∧
  Bound (receipt u v) (limit l u R n (ceiling n K M)) ∧
  (G.dist s t ≤ K → W ≤ M → ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
    w.length = G.dist s t ∧
    Meets v (fun z => Printed G s t z.1.1.1 ∧ z.1.2 = replay l z.2 ∧
      Sized (box R n) u p r l z.2 ∧ (total u z : ℝ) ≤ price l u R n T) T ((n:ℝ)^(-α)) ∧
    Meets (receipt u v) (Printed G s t) (price l u R n T) ((n:ℝ)^(-α)))

def RationalBound (β : ℝ) :=
  b.FitsLedger q h s t K M x β (b.rational q h ha s t K M x)

theorem rational_bound (hd : δ ≤ β) (hn : Fintype.card V = n)
    (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) :
    b.RationalBound q h ha s t K M x β := by
  have hc := b.costed q h s t hk hm x (b.budget q h s t hn hk hm x (Numbering.ports P))
  unfold RationalBound FitsLedger
  rw [b.rational_eq]
  exact ⟨rfl,hc.2.1,hc.2.2.2.1,fun hK hW w hp hw =>
    hc.2.2.2.2 hK hW w hp (hw.mono hd)⟩

end Beam.Bench

def RationalRuns (h : Public R g n δ α) (ha : a.Models R) (β : ℝ) :=
  ∀ {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p l r u : ℕ} {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r},
    Fintype.card V = n → ∀ (b : Bench P B O u) (s t : V) (K : ℕ) (M : ℝ),
      K ≤ n → M ≤ 2*(n:ℝ)^2 → ∀ x : Scratch R n,
        b.RationalBound (circuits R n) h ha s t K M x β

/-- One rational decision procedure for all orders and all measured
scales. The rest of the compiled queue remains instance-specific. -/
theorem electrical_rational (hb : 0 < β) (ha : 0 ≤ α) :
    ∃ (e g k n₀ : ℕ) (R : Rules), (1/2:ℝ)^e ≤ β ∧
      ∃ ht : (Tuning.ofPowers e g k).Models R, ∀ n ≥ n₀, ∃ h : Public R g n ((1/2:ℝ)^e) α,
        QueryRuns h (circuits R n) ∧ RationalRuns h ht β := by
  obtain ⟨e,g,k,n₀,R,he,ht,h⟩ := rational_public hb ha
  refine ⟨e,g,k,n₀,R,he,ht,fun n hn => ⟨h n hn,(h n hn).query_runs _,?_⟩⟩
  intro V A _ _ G p l r u P B O hv b s t K M hk hm x
  exact b.rational_bound _ _ ht s t K M x he hv hk hm

end Electrical
end PathPrinting
