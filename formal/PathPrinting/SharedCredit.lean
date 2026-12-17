module

public import PathPrinting.SharedProgram

@[expose] public section
noncomputable section
namespace PathPrinting.Job
open Paid

variable {P : Inventory} {Q : Pricing} {d k a : ℕ} {A B : Type} {p : Paid A} {f : A → Paid B}

def collect (n : ℕ) {v : Fin n → Paid A} (h : ∀ i, Job P d k a (v i)) :
    Job P d k (n*a) (Paid.collect n v) := by
  induction n with
  | zero =>
    rw [Paid.collect]
    exact pure _
  | succ n ih =>
    rw [Paid.collect,Nat.succ_mul,Nat.add_comm (n*a)]
    apply (h 0).seq
    intro x
    exact (ih (v := fun i => v i.succ) fun i => h i.succ).map _

/-- Issue the stated request, with its actual charge, before reserving
any unused part of the allowance. -/
def read {μ : PMF A} {w : ℕ} (h : P.Item A μ w) (ha : w ≤ a) (fee : ℕ) :
    Job P d k a (ticket μ fee) :=
  ⟨.ask μ w h (fun x => .gap (a-w+k*fee) (.done x)),by
    rw [Blueprint.erase,Timetable.flat,Recipe.law]
    simp only [Blueprint.erase,Timetable.flat,Recipe.bill,Paid.seq,ticket,PMF.bind_map,
      PMF.pure_map,PMF.map_comp,Function.comp_def,
      ← Nat.add_assoc,Nat.add_sub_of_le ha]
    rw [← PMF.bind_pure_comp]; rfl⟩

/-- Use the recipe's own preparation receipt. The continuation is
selected by the measured reply. The guard on the reply and deposit also
defines the code on zero-probability replies. -/
def financeIf (lift : ∀ {X μ w}, Q X μ w → P.Item X μ w) (hp : Builds Q p)
    (cost : A → ℕ) (good : A → Prop) [DecidablePred good]
    (u : ∀ x, good x → Job P d (k+1) (cost x) (f x))
    (h : ∀ z ∈ p.support, good z.1 ∧ cost z.1 ≤ k*z.2) (fallback : B) :
    Job P d (k+1) 0 (p.seq f) := by
  let r := Blueprint.copy lift d (Classical.choose hp.receipt)
  let follow (z : A × ℕ) : Blueprint P d B :=
    if he : good z.1 ∧ cost z.1 ≤ k*z.2 then
      ((u z.1 he.1).pad he.2).plan else .done fallback
  refine ⟨r.follow follow,?_⟩
  have hr : r.erase.flat.law = p.reveal :=
    (Blueprint.copy_law lift d _).trans (Classical.choose_spec hp.receipt)
  rw [Blueprint.erase_follow,Timetable.follow_law,hr]
  simp only [Paid.reveal,Paid.seq,PMF.bind_map,PMF.map_bind]
  apply Paid.bind_support
  intro z hz
  simp only [follow,dite_eq_left (h z hz),correct,PMF.map_comp,Function.comp_def]
  congr 1
  funext y
  exact Prod.ext rfl (by dsimp; ring)

def finance (lift : ∀ {X μ w}, Q X μ w → P.Item X μ w) (hp : Builds Q p)
    (cost : A → ℕ) (u : ∀ x, Job P d (k+1) (cost x) (f x))
    (h : ∀ z ∈ p.support, cost z.1 ≤ k*z.2) (fallback : B) :
    Job P d (k+1) 0 (p.seq f) :=
  financeIf lift hp cost (fun _ => True) (fun x _ => u x)
    (fun z hz => ⟨True.intro, h z hz⟩) fallback

end PathPrinting.Job
