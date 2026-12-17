module

public import PathPrinting.ShotReceipt

@[expose] public section
noncomputable section
namespace PathPrinting
variable {P : Inventory} {d j k a : ℕ} {A : Type} {p : Paid A}

namespace Blueprint

/-- A zero-depth plan has no child instruction, so it can also run inside
any larger allowance without accessing that allowance. -/
def atDepth (d : ℕ) (t : Blueprint P j A) (hj : j = 0) : Blueprint P d A :=
  match t with
  | .done z => .done z
  | .gap w t => .gap w (t.atDepth d hj)
  | .ask μ w op next => .ask μ w op fun x => (next x).atDepth d hj
  | .call h _ _ _ => False.elim (by omega)

theorem atDepth_law (d : ℕ) (t : Blueprint P j A) (hj : j = 0) :
    (t.atDepth d hj).erase.flat.law = t.erase.flat.law := by
  induction t with
  | done => rfl
  | gap w t ih => rw [atDepth,erase,erase,Timetable.flat,Timetable.flat,Recipe.law,Recipe.law,ih hj]
  | ask μ w op next ih =>
    simp only [atDepth,erase,Timetable.flat,Recipe.law,fun x => ih x hj]
  | call => omega

theorem plain_zero (t : Blueprint P j A) (hj : j = 0) : t.Plain := by
  induction t with
  | done => trivial
  | gap w t ih => exact ih hj
  | ask μ w op next ih => exact fun x => ih x hj
  | call => omega

end Blueprint

def Job.embed (d : ℕ) (t : Job P 0 k a p) : Job P d k a p :=
  ⟨t.plan.atDepth d rfl,(t.plan.atDepth_law d rfl).trans t.correct⟩

def Job.billed (d : ℕ) (t : Job P 0 1 0 p) : Job P d 1 0 p.reveal :=
  (t.withReceipt (t.plan.plain_zero rfl)).embed d

end PathPrinting
