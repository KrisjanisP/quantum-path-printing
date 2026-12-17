module

public import PathPrinting.TypedPlan
public import PathPrinting.PayAllow

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid
variable {Q : Pricing} {d j k a b : ℕ} {A B : Type} {p : Paid A} {f : A → Paid B}

namespace Timetable
variable {P : Pricing}

def follow (g : A → Timetable P d B) : Timetable P d A → Timetable P d B
  | .done z => g z
  | .gap w t => .gap w (t.follow g)
  | .ask μ w h r => .ask μ w h fun z => (r z).follow g
  | .call h m r u => .call h m r fun z => (u z).follow g

theorem follow_law (t : Timetable P d A) (g : A → Timetable P d B) :
    (t.follow g).flat.law = t.flat.law.seq fun z => (g z).flat.law := by
  induction t with
  | done z => simp only [follow,flat,Recipe.law,ret_seq]
  | gap w t ih => simp only [follow,flat,Recipe.law,ih,seq_assoc]
  | ask μ w h r ih => simp only [follow,flat,Recipe.law,ih,seq_assoc]
  | call h m r u _ ih => simp only [follow,flat,Recipe.law,Recipe.law_follow,ih,seq_assoc]

/-- Nonrecursive subroutines may use an existing shot recipe. -/
def copy (lift : ∀ {X μ w}, Q X μ w → P X μ w) (d : ℕ) : Recipe Q A → Timetable P d A
  | .stop z => .done z
  | .reserve w t => .gap w (copy lift d t)
  | .ask μ w h r => .ask μ w (lift h) fun z => copy lift d (r z)

theorem copy_law (lift : ∀ {X μ w}, Q X μ w → P X μ w) (d : ℕ) (r : Recipe Q A) :
    (copy lift d r).flat.law = r.law := by
  induction r <;> simp only [copy,flat,Recipe.law, *]

end Timetable

variable {P : Inventory}
namespace Blueprint

def follow (g : A → Blueprint P d B) : Blueprint P d A → Blueprint P d B
  | .done z => g z
  | .gap w t => .gap w (t.follow g)
  | .ask μ w op r => .ask μ w op fun z => (r z).follow g
  | .call h m r u => .call h m r fun z => (u z).follow g

theorem erase_follow (t : Blueprint P d A) (g : A → Blueprint P d B) :
    (t.follow g).erase = t.erase.follow fun z => (g z).erase := by
  induction t <;> simp only [follow,erase,Timetable.follow, *]

def copy (lift : ∀ {X μ w}, Q X μ w → P.Item X μ w) (d : ℕ) :
    Recipe Q A → Blueprint P d A
  | .stop z => .done z
  | .reserve w t => .gap w (copy lift d t)
  | .ask μ w h r => .ask μ w (lift h) fun z => copy lift d (r z)

theorem erase_copy (lift : ∀ {X μ w}, Q X μ w → P.Item X μ w) (d : ℕ) (r : Recipe Q A) :
    (copy lift d r).erase = Timetable.copy (P := P.price) (fun h => P.ok (lift h)) d r := by
  induction r <;> simp only [copy,erase,Timetable.copy, *]

theorem copy_law (lift : ∀ {X μ w}, Q X μ w → P.Item X μ w) (d : ℕ) (r : Recipe Q A) :
    (copy lift d r).erase.flat.law = r.law := by
  rw [erase_copy,Timetable.copy_law]

end Blueprint

/-- Store the operation and its operands before erasure. The reference
invoice includes the local deposit `a` and the common exchange rate `k`. -/
structure Job (P : Inventory) (d k a : ℕ) {A : Type} (p : Paid A) where
  plan : Blueprint P d A
  correct : plan.erase.flat.law = p.map fun z => (z.1,a+k*z.2)

namespace Job

abbrev code (t : Job P d k a p) := t.plan.erase

def ofSubsidy (lift : ∀ {X μ w}, Q X μ w → P.Item X μ w) (h : Subsidy Q k a p) :
    Job P d k a p :=
  let r := Classical.choose h
  ⟨Blueprint.copy lift d r,(Blueprint.copy_law lift d r).trans (Classical.choose_spec h)⟩

def pure (x : A) : Job P d k a (ret x) :=
  ⟨.gap a (.done x),by simp only [ret,PMF.pure_map,mul_zero,add_zero,Blueprint.erase,
    Timetable.flat,Recipe.bill]⟩

def same (t : Job P d k a p) {q : Paid A} (h : p = q) : Job P d k a q :=
  ⟨t.plan,by rw [← h,t.correct]⟩

def cast (t : Job P d k a p) (h : a = b) : Job P d k b p :=
  ⟨t.plan,by rw [← h,t.correct]⟩

def map (t : Job P d k a p) (g : A → B) : Job P d k a (p.send g) :=
  ⟨t.plan.follow (fun x => .done (g x)),by
    rw [Blueprint.erase_follow,Timetable.follow_law,t.correct]
    simp only [Blueprint.erase,Timetable.flat,Recipe.law,seq,send,PMF.bind_map,ret,PMF.pure_map,
      Nat.add_zero,PMF.map_comp,Function.comp_def]
    rw [← PMF.bind_pure_comp]; rfl⟩

def seq (t : Job P d k a p) (u : ∀ x, Job P d k b (f x)) :
    Job P d k (a+b) (p.seq f) :=
  ⟨t.plan.follow (fun x => (u x).plan),by
    simp only [Blueprint.erase_follow,Timetable.follow_law,correct,Paid.seq,PMF.bind_map,PMF.map_bind,
      PMF.map_comp,Function.comp_def,Nat.mul_add]
    congr 1
    funext x
    congr 1
    funext y
    exact Prod.ext rfl (by dsimp; omega)⟩

def pad (t : Job P d k a p) (h : a ≤ b) : Job P d k b p :=
  ⟨.gap (b-a) t.plan,by
    rw [Blueprint.erase,Timetable.flat,Recipe.law,t.correct]
    simp only [Paid.seq,PMF.pure_bind,PMF.map_comp,Function.comp_def]
    congr 1
    funext z
    exact Prod.ext rfl (by dsimp; omega)⟩

def charge (t : Job P d k 0 p) (cost : A → ℕ) :
    Job P d k 0 (p.map fun z => (z.1,z.2+cost z.1)) :=
  ⟨t.plan.follow fun x => .gap (k*cost x) (.done x),by
    simp only [Blueprint.erase_follow,Blueprint.erase,Timetable.follow_law,correct,
      Timetable.flat,Recipe.bill,Paid.seq,PMF.bind_map,
      PMF.pure_map,PMF.map_comp,Function.comp_def,Nat.mul_add,zero_add]
    rw [← PMF.bind_pure_comp]; rfl⟩

/-- Start the timer *after* spending the parent's entry unit. Even a
zero-cap attempt that cannot issue its first request pays that unit. -/
def enter (t : Job P j k 0 p) (hj : j < d) (hk : 0 < k) (m : ℕ)
    (u : ℕ := k*m) (hu : u = k*m := by rfl) :
    Job P d k 1 (p.timeout m) :=
  ⟨.call hj u t.plan (fun z => .done z),by
    subst u
    have he : t.plan.erase.flat.law = stretch k p := by simp only [t.correct,zero_add,stretch]
    simp only [Blueprint.erase,Timetable.flat,Recipe.law,Recipe.law_follow,Recipe.trim_law,he,
      stretch_timeout hk,seq_ret]
    simp only [Paid.seq,PMF.pure_bind,stretch,PMF.map_comp,Function.comp_def]⟩

theorem law (t : Job P d k 0 p) : t.code.flat.law = stretch k p := by
  simp only [code,t.correct,stretch,zero_add]

theorem run_law (t : Job P d k 0 p) (u e : ℕ) (h : u ≤ e) :
    (t.code.run u e).law = (stretch k p).timeout (e-u) := by
  rw [Timetable.run_eq _ _ _ h,Recipe.trim_law,t.law]

end Job
end PathPrinting
