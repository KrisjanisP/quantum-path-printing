module

public import PathPrinting.OrientPlan
public import PathPrinting.OrientStage

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Paid

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V} {c : V → ℕ}
  {p : D.Walk x y} {A : Kit} {R : Rules} {M ε Z T ζ : ℝ}

def inspect (A : Kit) (G D : SimpleGraph V) (c : V → ℕ) (x y : V) (R : Rules) :
    Paid (A.Setting × ((V × V) ⊕ (Fin A.b.count → Dial.Judgement D))) :=
  (A.screen G D c x y R).seq fun
    | (z,.inl s) => ret (z,Sum.inl s)
    | (z,.inr d) => ((A.dial c z.1 z.2).judgeRow D x y (2^z.1) R d).send
        fun t => (z,Sum.inr t)

def Inspected (A : Kit) (p : D.Walk x y) (R : Rules) (Z ζ : ℝ) :
    (V × V) ⊕ (Fin A.b.count → Dial.Judgement D) → Prop
  | .inl s => Forward p R s
  | .inr t => lightRate R.q R.D R.ξ*p.length < (p.length:ℝ)-Z ∧
      ∃ a, Admitted p R.q ζ a ∧ ∀ i, Dial.Kept p R ζ (a i) (t i)

def inspectPrice (A : Kit) (T : ℝ) := A.screenPrice T + A.b.count*(9*T)

theorem Fits.inspect_meets (h : A.Fits R M (ε/2/2)) (he : 0 < ε)
    (hz : 0 < ζ) (hη : 5*ζ ≤ lightRate R.q R.D R.ξ) (hθ : A.P.θ ≤ R.γ*ζ/4096)
    (hT : 0 ≤ T) (hZ : IsResistance D x y Z)
    (hr : ∀ q : D.Walk x y, q.length = D.dist x y → Locality.Resists q R.γ)
    (ha : Meets (A.screen G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ A.Screened p R Z ζ z.2) (A.screenPrice T) (ε/2)) :
    Meets (A.inspect G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ A.Inspected p R Z ζ z.2) (A.inspectPrice T) ε := by
  refine Meets.weaken ?_ (fun _ hx => hx) le_rfl (le_of_eq (add_halves ε))
  apply ha.seq (half_pos he).le
  rintro ⟨z, (s|a)⟩ ⟨hl,ho⟩
  · exact ret_meets ⟨hl,ho⟩ (by positivity) (half_pos he).le
  · obtain ⟨hgap,had⟩ := ho
    have ht := orient_gap (Nat.cast_nonneg (α := ℝ) p.length) h.fixed.fit.gamma
      hl.2.2.upper hz hη hθ h.precise.pos.le
    have hm := hl.2.1.judge_meets hl.2.2 (A.orient_scale z.1) hr hZ hgap
      (by linarith : 2*ζ ≤ lightRate R.q R.D R.ξ) ht had
    apply (hm.weaken (fun _ hx => hx) le_rfl (h.orient_risk he)).send
    exact fun _ hk => ⟨hl,hgap,a,had,hk⟩

end PathPrinting.Electrical.Kit
