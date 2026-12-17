module

public import PathPrinting.SingleLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

variable {Ω A B D : Type} {q : Menu Ω} {S : q.Index → Prop}
  {P : Pricing} {m : PMF D} {v : D → Ω}

def fee (extra : ∀ i, q.Answer i → ℕ) : Dialogue q A → Ω → ℕ
  | .stop _, _ => 0
  | .ask i k, w => q.price i + (extra i (q.read i w) + (k (q.read i w)).fee extra w)

theorem fee_bind (extra : ∀ i, q.Answer i → ℕ)
    (t : Dialogue q A) (k : A → Dialogue q B) (w : Ω) :
    (t.bind k).fee extra w = t.fee extra w + (k (t.eval w)).fee extra w := by
  induction t with
  | stop a => simp [bind, fee, eval]
  | ask i next ih => simp [bind, fee, eval, ih, Nat.add_assoc]

def paying (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, P (q.Answer i) (law i) (q.price i))
    (extra : ∀ i, q.Answer i → ℕ) : Dialogue q A → Recipe P A
  | .stop a => .stop a
  | .ask i k => .ask _ _ (ok i) (fun b => .reserve (extra i b) (paying law ok extra (k b)))

theorem Once.fee_congr {t : Dialogue q A} (h : t.Once S)
    (extra : ∀ i, q.Answer i → ℕ) {u v : Ω}
    (he : ∀ i, S i → q.read i u = q.read i v) : t.fee extra u = t.fee extra v := by
  induction t generalizing S with
  | stop => rfl
  | ask i next ih =>
    rw [fee,fee,he i h.1,ih _ (h.2 _) (fun j hj => he j hj.1)]

theorem Once.paying_law {t : Dialogue q A} (h : t.Once S)
    (hf : ∀ i, Fresh P q m v i) (extra : ∀ i, q.Answer i → ℕ) :
    (t.paying (marginal q m v) (marginal_allowed hf) extra).law =
      m.map (fun d => (t.eval (v d),t.fee extra (v d))) := by
  induction t generalizing S with
  | stop a =>
    simp only [paying,Recipe.law,eval,fee,Paid.ret]
    exact (PMF.map_const _ _).symm
  | ask i next ih =>
    obtain ⟨X,p,put,reply,_,hl,hi,ho⟩ := hf i
    rw [paying,Recipe.law,Paid.seq,ticket,PMF.bind_map,marginal_eq hl hi,PMF.bind_map]
    conv_rhs => arg 2; rw [← hl]
    rw [PMF.map_bind]
    congr 1
    funext x
    have he (d : D) (j : q.Index) (hj : S j ∧ j ≠ i) :
        q.read j (v (put x d)) = q.read j (v d) := ho j hj.2 x d
    have e (d : D) : (ask i next).eval (v (put x d)) = (next (reply x)).eval (v d) := by
      rw [eval,hi]
      exact (h.2 _).congr (he d)
    have ef (d : D) : (ask i next).fee extra (v (put x d)) =
        q.price i + (extra i (reply x) + (next (reply x)).fee extra (v d)) := by
      rw [fee,hi,(h.2 _).fee_congr extra (he d)]
    simp only [Function.comp_apply,Recipe.law,Paid.seq,PMF.pure_bind]
    rw [ih _ (h.2 _)]
    simp only [PMF.map_comp,Function.comp_def]
    congr 1
    funext d
    simp only [e,ef]

theorem Once.paying_law_of_eq {t : Dialogue q A} (h : t.Once S)
    (hf : ∀ i, Fresh P q m v i) (extra : ∀ i, q.Answer i → ℕ)
    (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, P (q.Answer i) (law i) (q.price i))
    (he : ∀ i, marginal q m v i = law i) :
    (t.paying law ok extra).law = m.map (fun d => (t.eval (v d),t.fee extra (v d))) := by
  have : marginal q m v = law := funext he
  subst law
  exact h.paying_law hf extra

end PathPrinting.Dialogue
