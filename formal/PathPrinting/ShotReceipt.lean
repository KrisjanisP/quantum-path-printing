module

public import PathPrinting.SharedCredit

@[expose] public section
noncomputable section
namespace PathPrinting

variable {P : Inventory} {d k a b : ℕ} {A B : Type} {p : Paid A} {f : A → Paid B}

namespace Blueprint

/-- A shot is plain if none of its branches calls a child. -/
def Plain : Blueprint P d A → Prop
  | .done _ => True
  | .gap _ t => t.Plain
  | .ask _ _ _ r => ∀ x, (r x).Plain
  | .call _ _ _ _ => False

namespace Plain

theorem done (x : A) : (Blueprint.done (P := P) (d := d) x).Plain := True.intro

theorem gap {t : Blueprint P d A} (h : t.Plain) (w : ℕ) :
    (Blueprint.gap w t).Plain := h

theorem ask {X : Type} {μ : PMF X} {w : ℕ} (op : P.Item X μ w)
    {r : X → Blueprint P d A} (h : ∀ x, (r x).Plain) :
    (Blueprint.ask μ w op r).Plain := h

theorem follow {t : Blueprint P d A} {g : A → Blueprint P d B}
    (h : t.Plain) (hg : ∀ x, (g x).Plain) : (t.follow g).Plain := by
  induction t with
  | done x => exact hg x
  | gap w t ih => exact (ih h hg).gap w
  | ask μ w op r ih => exact ask op (fun x => ih x (h x) hg)
  | call hj m r u _ _ => exact False.elim h

end Plain

/-- Keep the requests and collect their own charges in the return value.
The call case is outside the domain of `receipt_law`. -/
def receipt : Blueprint P d A → Blueprint P d (A × ℕ)
  | .done x => .done (x,0)
  | .gap w t => .gap w (t.receipt.follow fun z => .done (z.1,w+z.2))
  | .ask μ w op r => .ask μ w op fun x =>
      (r x).receipt.follow fun z => .done (z.1,w+z.2)
  | t@(.call _ _ _ _) => t.follow fun x => .done (x,0)

theorem receipt_law (t : Blueprint P d A) (h : t.Plain) :
    t.receipt.erase.flat.law = t.erase.flat.law.reveal := by
  induction t with
  | done x =>
    simp [receipt,erase,Timetable.flat,Recipe.law,Paid.ret,Paid.reveal,PMF.pure_map]
  | gap w t ih =>
    simp only [receipt,erase,Timetable.flat,Recipe.law,erase_follow,Timetable.follow_law,ih h]
    simp [Paid.reveal,Paid.seq,Paid.ret,PMF.pure_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
    rfl
  | ask μ w op r ih =>
    have hr (x) := ih x (h x)
    simp only [receipt,erase,Timetable.flat,Recipe.law,erase_follow,Timetable.follow_law,hr]
    simp [Paid.reveal,Paid.seq,Paid.ret,ticket,PMF.pure_map,PMF.map_bind,
      PMF.bind_map,PMF.map_comp,Function.comp_def]
    rfl
  | call hj m r u _ _ => exact False.elim h

end Blueprint

namespace Job

theorem plain_pure (x : A) : (pure (P := P) (d := d) (k := k) (a := a) x).plan.Plain :=
  (Blueprint.Plain.done x).gap a

theorem plain_map (t : Job P d k a p) (g : A → B) (h : t.plan.Plain) :
    (t.map g).plan.Plain :=
  h.follow (fun x => Blueprint.Plain.done (g x))

theorem plain_seq (t : Job P d k a p) (u : ∀ x, Job P d k b (f x))
    (h : t.plan.Plain) (hu : ∀ x, (u x).plan.Plain) : (t.seq u).plan.Plain :=
  h.follow hu

theorem plain_same (t : Job P d k a p) {q : Paid A} (e : p = q) (h : t.plan.Plain) :
    (t.same e).plan.Plain := h

/-- Expose the debit of a plain shot without choosing a different recipe. -/
def withReceipt (t : Job P d 1 0 p) (h : t.plan.Plain) : Job P d 1 0 p.reveal := by
  have ht : t.plan.erase.flat.law = p := by
    rw [t.correct]
    simp only [zero_add,one_mul]
    exact PMF.map_id p
  refine ⟨t.plan.receipt,?_⟩
  rw [t.plan.receipt_law h,ht]
  simp only [zero_add,one_mul]
  exact (PMF.map_id p.reveal).symm

/-- Use the debit reported by the supplied shot to fund its continuation.
The guard also specifies what to do on zero-probability replies. -/
def fund (t : Job P d 1 0 p.reveal)
    (cost : A → ℕ) (good : A → Prop) [DecidablePred good]
    (u : ∀ x, good x → Job P d (k+1) (cost x) (f x))
    (h : ∀ z ∈ p.support, good z.1 ∧ cost z.1 ≤ k*z.2) (fallback : B) :
    Job P d (k+1) 0 (p.seq f) := by
  let follow (z : A × ℕ) : Blueprint P d B :=
    if he : good z.1 ∧ cost z.1 ≤ k*z.2 then
      ((u z.1 he.1).pad he.2).plan else .done fallback
  refine ⟨t.plan.follow follow,?_⟩
  have ht : t.plan.erase.flat.law = p.reveal := by
    rw [t.correct]
    simp only [zero_add,one_mul]
    exact PMF.map_id p.reveal
  rw [Blueprint.erase_follow,Timetable.follow_law,ht]
  simp only [Paid.reveal,Paid.seq,PMF.bind_map,PMF.map_bind]
  apply Paid.bind_support
  intro z hz
  simp only [follow,dite_eq_left (h z hz),correct,PMF.map_comp,Function.comp_def]
  congr 1
  funext y
  exact Prod.ext rfl (by dsimp; ring)

end Job
end PathPrinting
