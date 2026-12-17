module

public import PathPrinting.ShotFlat
public import PathPrinting.PayTicket

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid

/-- A fixed-price reading with an explicit child-free plan. -/
structure FixedRead (P : Inventory) (w : ℕ) {A : Type} (μ : PMF A) where
  job : Job P 0 1 0 (ticket μ w)

namespace FixedRead

variable {P : Inventory} {w s d k : ℕ} {A B : Type} {μ : PMF A} {f : A → PMF B}

theorem law (t : FixedRead P w μ) : t.job.plan.erase.flat.law = ticket μ w := by
  rw [t.job.correct]
  simp only [zero_add,one_mul]
  exact PMF.map_id _

def pure (P : Inventory) (w : ℕ) (x : A) : FixedRead P w (PMF.pure x) :=
  ⟨⟨.gap w (.done x),by simp [Blueprint.erase,Timetable.flat,Recipe.bill,ticket,PMF.pure_map]⟩⟩

def ask (op : P.Item A μ w) (h : w ≤ s) : FixedRead P s μ := by
  refine ⟨⟨.ask μ w op (fun x => .gap (s-w) (.done x)),?_⟩⟩
  simp only [Blueprint.erase,Timetable.flat,Recipe.law,seq,ticket,PMF.bind_map,PMF.pure_bind,
    Paid.ret,PMF.pure_map,PMF.map_comp,Function.comp_def,zero_add,one_mul,add_zero,
    Nat.add_sub_of_le h]
  rw [← PMF.bind_pure_comp]
  rfl

def bind (t : FixedRead P w μ) (u : ∀ x, FixedRead P s (f x)) :
    FixedRead P (w+s) (μ.bind f) :=
  ⟨(t.job.seq (fun x => (u x).job)).same (ticket_chain μ f w s).symm⟩

def map (t : FixedRead P w μ) (g : A → B) : FixedRead P w (μ.map g) :=
  ⟨(t.job.map g).same (by simp only [send,ticket,PMF.map_comp,Function.comp_def])⟩

/-- Only the public guard is evaluated. Its failure case requires no
decision procedure for support and no selection of a supported reply. -/
def bindIf (t : FixedRead P w μ) (good : A → Prop) [DecidablePred good]
    (h : ∀ x ∈ μ.support, good x) (fallback : B) (u : ∀ x, good x → FixedRead P s (f x)) :
    FixedRead P (w+s) (μ.bind f) := by
  let g (x : A) := if good x then f x else PMF.pure fallback
  have he : μ.bind f = μ.bind g := Paid.bind_support μ fun x hx => (ite_eq_left (h x hx)).symm
  rw [he]
  apply t.bind
  intro x
  unfold g
  split
  · exact u x ‹_›
  · exact pure _ _ _

/-- Pad the branch using the measured command debit, not the sampled
answer. The bound is needed only on the support of the paid law. -/
def settle {p : Paid A} (t : Job P 0 1 0 p) (h : Bound p w) :
    FixedRead P w (p.map Prod.fst) := by
  refine ⟨⟨(t.billed 0).plan.follow (fun z => .gap (w-z.2) (.done z.1)),?_⟩⟩
  rw [Blueprint.erase_follow,Timetable.follow_law,Job.correct]
  simp only [Blueprint.erase,Timetable.flat,Recipe.bill,seq,reveal,ticket,PMF.bind_map,
    PMF.pure_map,PMF.map_comp,Function.comp_def,one_mul,zero_add]
  rw [← PMF.bind_pure_comp]
  apply Paid.bind_support
  intro z hz
  simp only [Function.comp_def,Nat.add_sub_of_le (h z hz)]

/-- Use the fixed allowance as a deposit and charge the public row fee
at the enclosing exchange rate. -/
def install (t : FixedRead P w μ) (d k fee : ℕ) : Job P d k w (ticket μ fee) := by
  refine ⟨(t.job.plan.atDepth d rfl).follow (fun x => .gap (k*fee) (.done x)),?_⟩
  rw [Blueprint.erase_follow,Timetable.follow_law,Blueprint.atDepth_law,t.law]
  simp only [Blueprint.erase,Timetable.flat,Recipe.bill,seq,ticket,PMF.bind_map,
    PMF.pure_map,PMF.map_comp,Function.comp_def]
  rw [← PMF.bind_pure_comp]
  rfl

end FixedRead
end PathPrinting
