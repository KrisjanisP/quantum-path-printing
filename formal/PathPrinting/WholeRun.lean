module

public import PathPrinting.WholePlan
public import PathPrinting.ShotNative
public import PathPrinting.ShotCross

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical Ten Spool Board Beam Paid

variable {R : Rules} {g n : ℕ} {δ β α : ℝ} {a : Tuning}

namespace Beam.Bench
variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p l r u : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  (h : Public R g n δ α) (ha : a.Models R) (s t : V)
  (K M : ℕ) (x : Scratch R n)

/-- In this run the cap is an integer input. The actual boot uses the
finite word; the real square root appears only in the comparison law. -/
def whole : Paid (Entry V) :=
  (b.kit (box R n)).record (settingOf P)
    (startQueue (ha.circuit n) (Socket.ports P) (fun _ => 2^p) h s t x ha.wiredControl
      (limitWord n K M).toNat (a.ticks n))

theorem whole_eq (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    b.whole h ha s t K M x = b.rational (circuits R n) h ha s t K M x := by
  unfold whole rational connected
  rw [ha.circuit_eq,ha.wiredControl_eq,h.limitWord_val hk hm,ha.ticks g]

theorem whole_bound (hd : δ ≤ β) (hn : Fintype.card V = n)
    (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    b.FitsLedger (circuits R n) h s t K M x β (b.whole h ha s t K M x) := by
  rw [b.whole_eq h ha s t K M x hk hm]
  exact b.rational_bound _ h ha s t K M x hd hn hk (by exact_mod_cast hm)

end Beam.Bench

def WholeRuns (h : Public R g n δ α) (ha : a.Models R) (β : ℝ) :=
  ∀ {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p l r u : ℕ} {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r},
    Fintype.card V = n → ∀ (b : Bench P B O u) (s t : V) (K M : ℕ),
      K ≤ n → M ≤ 2*n^2 → ∀ x : Scratch R n,
        b.FitsLedger (circuits R n) h s t K M x β (b.whole h ha s t K M x)

/-- The same integer parameters generate all the numerical dimensions
for every sufficiently large graph. The fixed-instance queue receives
the rational predicates, generated timer, fuel and initial cap. -/
theorem electrical_whole (hb : 0 < β) (ha : 0 ≤ α) :
    ∃ (e g k u n₀ : ℕ) (R : Rules), (1/2:ℝ)^e ≤ β ∧
      ∃ ht : (Tuning.ofPowers e g k).Models R, ∀ n ≥ n₀, ∃ h : Public R g n ((1/2:ℝ)^e) α,
        (Tuning.ofPowers e g k).numbers g u n = Tuning.installed R g n ∧
        QueryRuns h (circuits R n) ∧ WholeRuns h ht β := by
  obtain ⟨e,g,k,n₀,R,he,ht,h⟩ := rational_public hb ha
  refine ⟨e,g,k,R.confidence,n₀,R,he,ht,fun n hn =>
    ⟨h n hn,ht.numbers (h n hn),(h n hn).query_runs _,?_⟩⟩
  intro V A _ _ G p l r u P B O hv b s t K M hk hm x
  exact b.whole_bound _ ht s t K M x he hv hk hm

end PathPrinting.Electrical
