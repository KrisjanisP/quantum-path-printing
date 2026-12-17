module

public import PathPrinting.ArborMap
public import PathPrinting.SingleQueries

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search
open SimpleGraph Dialogue

variable {V : Type} [Fintype V] {F : SimpleGraph V} (Q : Search F)
    (P : Sym2 V → Bool) (n k : ℕ)

/-- Every distinct pair of names can be a wire reply. There is no
membership proof for the input graph in the public alphabet. -/
abbrev Wire (V : Type) := (⊤ : SimpleGraph V).edgeSet

def wire (e : F.edgeSet) : Wire V :=
  ⟨e.val,SimpleGraph.edgeSet_mono le_top e.property⟩

def wide : Search (⊤ : SimpleGraph V) := ⟨Q.root,Q.c,Q.b,Q.K,P⟩

def wideTest : Q.Test → (Q.wide P).Test
  | .inl t => .inl t
  | .inr (i,.inl (e,x,y)) => .inr (i,.inl (e.map wire,x,y))
  | .inr (i,.inr d) => .inr (i,.inr d)

def wideAddr : Q.Address n k → (Q.wide P).Address n k
  | .inl (p,t) => .inl (p,Q.wideTest P t)
  | .inr d => .inr d

def wideReply : ∀ i, (Q.edgeMenu n k).Answer i →
    ((Q.wide P).edgeMenu n k).Answer (Q.wideAddr P n k i)
  | .inl (_, _), v => v
  | .inr _, e => (e : Option F.edgeSet).map wire

def widen : Inclusion (Q.edgeMenu n k) ((Q.wide P).edgeMenu n k) where
  addr := Q.wideAddr P n k
  cast := Q.wideReply P n k
  price := by
    rintro (⟨_,_ | ⟨_,_ | _⟩⟩ | _) <;> rfl

abbrev Agrees {A : Type} := @Inclusion.Matches _ _ A _ _ (Q.widen P n k)

def Genuine (F : SimpleGraph V) : Option (V × V) → Prop
  | none => True
  | some (x,y) => F.Adj x y

theorem wider_clock (j r : ℕ) :
    Q.Agrees P n k (fun _ => True) (Q.clockScan n k j r) ((Q.wide P).clockScan n k j r) := by
  induction r generalizing j with
  | zero => exact .stop trivial
  | succ r ih =>
    by_cases hj : j ≤ Q.K
    · have h' : j ≤ (Q.wide P).K := hj
      rw [clockScan,clockScan,dite_eq_left hj,dite_eq_left h']
      apply Inclusion.Matches.ask
      intro v
      change ℝ at v
      by_cases hv : v ≤ 1/128
      · exact by erw [ite_eq_left hv,ite_eq_left hv]; exact .stop trivial
      · erw [ite_eq_right hv,ite_eq_right hv]
        exact ih (j+1)
    · have h' : ¬ j ≤ (Q.wide P).K := hj
      rw [clockScan,clockScan,dite_eq_right hj,dite_eq_right h']
      exact .stop trivial

end PathPrinting.Forest.Search
