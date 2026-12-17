module

public import PathPrinting.SingleUse
public import PathPrinting.DemandLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

variable {Ω A D : Type} {q : Menu Ω} {S : q.Index → Prop}
  {P : Pricing} {m : PMF D} {v : D → Ω}

theorem Once.work_congr {t : Dialogue q A} (h : t.Once S) {u v : Ω}
    (he : ∀ i, S i → q.read i u = q.read i v) : t.work u = t.work v := by
  induction t generalizing S with
  | stop => rfl
  | ask i next ih =>
    rw [work,work,he i h.1,ih _ (h.2 _) (fun j hj => he j hj.1)]

def marginal (q : Menu Ω) (m : PMF D) (v : D → Ω) (i : q.Index) :=
  m.map (fun d => q.read i (v d))

theorem marginal_eq {X : Type} {i : q.Index} {p : PMF X} {put : X → D → D}
    {reply : X → q.Answer i} (hl : p.bind (fun x => m.map (put x)) = m)
    (hi : ∀ x d, q.read i (v (put x d)) = reply x) :
    marginal q m v i = p.map reply := by
  unfold marginal
  rw [← hl,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def,hi]
  change p.bind (fun x => m.map (Function.const D (reply x))) = _
  simp only [PMF.map_const]
  rfl

theorem marginal_allowed (hf : ∀ i, Fresh P q m v i) (i : q.Index) :
    P (q.Answer i) (marginal q m v i) (q.price i) := by
  obtain ⟨X,p,put,reply,ok,hl,hi,_⟩ := hf i
  rw [marginal_eq hl hi]
  exact ok

/-- Every visit issues a fresh request, with no lookup of previous
addresses. The final reservation is computed from the answer and the
running total of prices, including any incoming debit `s`. -/
def direct (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, P (q.Answer i) (law i) (q.price i)) (price : A → ℕ) :
    Dialogue q A → ℕ → Recipe P A
  | .stop a, s => .reserve (price a - s) (.stop a)
  | .ask i next, s =>
    .ask _ _ (ok i) (fun b => direct law ok price (next b) (s + q.price i))

theorem Once.direct_law {t : Dialogue q A} (h : t.Once S) (hf : ∀ i, Fresh P q m v i)
    (price : A → ℕ) (s : ℕ) (hc : ∀ d, s + t.work (v d) ≤ price (t.eval (v d))) :
    (t.direct (marginal q m v) (marginal_allowed hf) price s).law =
      m.map (fun d => (t.eval (v d),price (t.eval (v d)) - s)) := by
  induction t generalizing S s with
  | stop a =>
    simp only [direct,Recipe.bill,eval]
    exact (PMF.map_const _ _).symm
  | ask i next ih =>
    obtain ⟨X,p,put,reply,_,hl,hi,ho⟩ := hf i
    rw [direct,Recipe.law,Paid.seq,ticket,PMF.bind_map,marginal_eq hl hi,PMF.bind_map]
    conv_rhs => arg 2; rw [← hl]
    rw [PMF.map_bind]
    congr 1
    funext x
    have he (d : D) (j : q.Index) (hj : S j ∧ j ≠ i) :
        q.read j (v (put x d)) = q.read j (v d) := ho j hj.2 x d
    have e (d : D) : (ask i next).eval (v (put x d)) = (next (reply x)).eval (v d) := by
      rw [eval,hi]
      exact (h.2 _).congr (he d)
    have hw (d : D) :
        s + q.price i + (next (reply x)).work (v d) ≤ price ((next (reply x)).eval (v d)) := by
      have hh := hc (put x d)
      rw [e,work,hi,← Nat.add_assoc] at hh
      rwa [(h.2 _).work_congr (he d)] at hh
    simp only [Function.comp_apply]
    rw [ih _ (h.2 _) _ hw,PMF.map_comp,PMF.map_comp]
    congr 1
    funext d
    simp only [Function.comp_def,e,Prod.mk.injEq,true_and]
    have := hw d
    omega

end PathPrinting.Dialogue
