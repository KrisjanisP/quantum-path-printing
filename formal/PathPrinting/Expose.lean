module

public import PathPrinting.Recipe
public import PathPrinting.TimedTree

@[expose] public section
noncomputable section
namespace PathPrinting

variable {Ω D : Type} {q : Menu Ω} {P : Pricing} {m : PMF D}

/-- Resample the full proof-side cell without changing the table law.
The admissible request gives only the statistic `reply`. -/
def Fresh (P : Pricing) (q : Menu Ω) (m : PMF D) (v : D → Ω) (i : q.Index) :=
  ∃ (X : Type) (p : PMF X) (put : X → D → D) (reply : X → q.Answer i),
    P (q.Answer i) (p.map reply) (q.price i) ∧ p.bind (fun x => m.map (put x)) = m ∧
    (∀ x d, q.read i (v (put x d)) = reply x) ∧
    ∀ j, j ≠ i → ∀ x d, q.read j (v (put x d)) = q.read j (v d)

def Exposes (P : Pricing) (q : Menu Ω) (m : PMF D) (v : D → Ω) :=
  ∀ i, (∃ b, ∀ d, q.read i (v d) = b) ∨ Fresh P q m v i

/-- After a first access its value is fixed throughout the residual
decision problem. All other fresh addresses still split independently. -/
theorem Exposes.fix {v : D → Ω} (h : Exposes P q m v)
    {i : q.Index} (u : D → D) (b : q.Answer i)
    (hi : ∀ d, q.read i (v (u d)) = b)
    (ho : ∀ j, j ≠ i → ∀ d, q.read j (v (u d)) = q.read j (v d)) :
    Exposes P q m (fun d => v (u d)) := by
  intro j
  by_cases hj : j = i
  · subst j; exact .inl ⟨b,hi⟩
  rcases h j with ⟨a,ha⟩ | ⟨X,p,put,ans,ok,law,hj',hrest⟩
  · exact .inl ⟨a,fun d => ha (u d)⟩
  · right
    refine ⟨X,p,put,ans,ok,law,fun x d => (ho j hj _).trans (hj' x d),?_⟩
    intro k hk x d
    by_cases hki : k = i
    · subst k
      exact (hi _).trans (hi _).symm
    · exact (ho k hki _).trans ((hrest k hk x d).trans (ho k hki _).symm)

end PathPrinting
