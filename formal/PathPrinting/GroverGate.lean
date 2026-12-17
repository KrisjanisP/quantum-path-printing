module

public import PathPrinting.GroverDevice

@[expose] public section
noncomputable section
namespace PathPrinting.Grover
open Paid Physical Balls

variable {X : Type}

/-- Charge the fixed reservation only after the affordability test.
The inner count records actual calls, never fed to the continuation. -/
def admitTicket (p : Unit → Paid X) (k M : ℕ) : Paid (Option X × ℕ) :=
  if k ≤ M then (p ()).map (fun z => ((some z.1,z.2),k))
  else PMF.pure ((none,0),M)

theorem admitTicket_counts {p : Unit → Paid X} {k : ℕ} (h : Bound (p ()) k) (M : ℕ)
    {z : (Option X × ℕ) × ℕ} (hz : z ∈ (admitTicket p k M).support) :
    z.1.2 ≤ z.2 ∧ z.2 ≤ M := by
  unfold admitTicket at hz
  split at hz
  · obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ⟨h x hx,by assumption⟩
  · obtain rfl : z = ((none,0),M) := by simpa using hz
    exact ⟨Nat.zero_le _,le_rfl⟩

theorem admitTicket_law (p : Unit → Paid X) (k M : ℕ) :
    (admitTicket p k M).send Prod.fst = (reserve (forget (p ())) k).timeout M := by
  by_cases h : k ≤ M
  · simp only [admitTicket,ite_eq_left h,send,timeout,reserve,forget,PMF.map_comp,
      Function.comp_def]
  · simp only [admitTicket,ite_eq_right h,send,timeout,reserve,forget,PMF.pure_map,
      PMF.map_comp,Function.comp_def]
    exact (PMF.map_const _ _).symm

namespace Router
variable {V A : Type} {n w : ℕ} (R : Router V A n w) (O : A → Word w)

def issue (r : ℕ) (f : V → Bool) (M : ℕ) :=
  admitTicket (fun _ => R.execute O r f) (ticket n r) M

theorem refused (r : ℕ) (f : V → Bool) {M : ℕ} (h : M < ticket n r) :
    R.issue O r f M = PMF.pure ((none,0),M) := by
  simp [issue,admitTicket,h.not_ge]

theorem issue_counts (r : ℕ) (f : V → Bool) (M : ℕ) {z : (Option (Option V) × ℕ) × ℕ}
    (hz : z ∈ (R.issue O r f M).support) : z.1.2 ≤ z.2 ∧ z.2 ≤ M :=
  admitTicket_counts (p := fun _ => R.execute O r f) (R.execute_bound O r f) M hz

theorem issue_eq {c : V → ℕ} {B : Bank V c} {v : V} {R : Router V A (c v) w}
    {O : A → Word w} (h : R.answer O = B v) (r : ℕ) (f : V → Bool) (M : ℕ) :
    (R.issue O r f M).send Prod.fst = (locate B r v f).timeout M := by
  rw [issue,admitTicket_law,locate_eq h]

end Router
end PathPrinting.Grover
