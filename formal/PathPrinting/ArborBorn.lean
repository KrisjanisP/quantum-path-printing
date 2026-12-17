module

public import PathPrinting.ArborAccess
public import PathPrinting.BusExperiment

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Born.map {C I X Y : Type} [Fintype C] [Fintype I] {v : C → EuclideanSpace ℝ I}
    {r : C × I → X} {μ : PMF X} (h : Born v r μ) (hv : (∑ j, ‖v j‖^2) = 1) (f : X → Y) :
    Born v (f ∘ r) (μ.map f) := by
  classical
  let w := fun i : C × I => v i.1 i.2
  have hw : (∑ i, (w i)^2) = 1 := by
    rw [Fintype.sum_prod_type]
    simpa [EuclideanSpace.real_norm_sq_eq,w] using hv
  have he : BornOn w r μ := ⟨hw,h⟩
  rw [← he.observe_eq,BornOn.observe,PMF.map_comp]
  intro y
  rw [PMF.map_apply,tsum_fintype,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i _
    rw [PMF.ofFintype_apply]
    rw [@eq_comm Y y ((f ∘ r) i)]
    by_cases hz : f (r i) = y <;> simp [hz,w]
  · intro i _
    split <;> positivity

namespace Forest.Arbor
open Physical Slots
open scoped GraphFlow

abbrev population (n : ℕ) := Fintype.card (Fin n)
abbrev digits (n : ℕ) := Nat.clog 2 (population n)
abbrev seats (n D : ℕ) := fun _ : Fin n => slotCapacity D

/-- Reject the null code and diagonal pairs. The decision only uses
equality of public names, even on a word outside the walk image. -/
def wires {n : ℕ} : Option (Sym2 (Fin n)) → Flag (Fin n)
  | none => none
  | some e => if h : e.IsDiag then none
    else some ⟨e,by rw [Search.Wire,SimpleGraph.edgeSet_top]; exact h⟩

variable {n a D : ℕ} {X : Type} {G F : SimpleGraph (Fin n)}

theorem wires_eq (z : Option F.edgeSet) :
    wires (z.map Subtype.val) = z.map Search.wire := by
  cases z with
  | none => rfl
  | some e =>
    have h : e.val ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := (Search.wire e).property
    rw [SimpleGraph.edgeSet_top] at h
    simp only [Option.map_some,wires,dite_eq_right (show ¬e.val.IsDiag from h)]
    rfl

/-- A walk's public pin information. A one-pin address carries the
target predicate, while a two-pin address carries a relative sign. -/
inductive Mount (n : ℕ) where
  | one (x : Fin n) (target : TargetData (Fin n) (names (Fin n)))
  | two (x y : Fin n) (negative : Bool)

def Mount.data : Mount n → TargetData (Fin n) (names (Fin n))
  | .one _ g => g
  | .two .. => (none,none)

def Mount.Legal : Mount n → Prop
  | .one .. => True
  | .two x y neg => x = y → neg = true

/-- A record before coding and before any graph, port order or oracle.
The numerical height, unlike the stored scale T, sets the local bus width. -/
structure Line (n a : ℕ) (X : Type) where
  T : ℕ
  mask : FilterData (Fin n) (a+5) T
  pins : Mount n
  height : ℕ
  clock : ℕ
  prec : ℕ
  post : Option (Sym2 (Fin n)) → X
  null : X

namespace Line
variable (L : Line n a X)

structure Ready : Prop where
  scale : L.T ≤ 8*population n
  pins : L.pins.Legal
  dyadic : L.height = 2^Nat.log 2 L.height
  height : L.height ≤ 2^(21*digits n)
  time : 2 ≤ L.clock
  clock : L.clock ≤ 2^(31*digits n)
  prec : L.prec ≤ 17

def target (D : ℕ) := {y | TargetData.test (seats n D) (vertexLabels (Fin n)) L.pins.data y}

def logical (D : ℕ) (F : SimpleGraph (Fin n)) : WalkReadout (Fin n) X :=
  let tag := fun {I E : Type} (i : Idx I F.edgeSet E) =>
    L.post ((edgeTag I F.edgeSet E i).map Subtype.val)
  match L.pins with
  | .one x _ => ⟨F,seats n D,L.height,Unit,fun _ => x,1,fun _ => 1,L.target D,L.prec,tag,L.null⟩
  | .two x y neg => ⟨F,seats n D,L.height,Bool,fun i => if i then x else y,
      Slots.scale,signs (signOf neg),∅,L.prec,tag,L.null⟩

def Correct (G : SimpleGraph (Fin n)) (D : ℕ) (μ : PMF X) (w : ℕ)
    (hu : 0 < digits n) : Prop :=
  L.Ready ∧ ∃ F ≤ G, Adapter.Keeps G F (FilterData.accept hu L.mask) ∧
    (L.logical D F).Realizes L.clock μ w

theorem reports (D : ℕ) (F : SimpleGraph (Fin n)) : (L.logical D F).Reports L.post := by
  unfold logical
  split <;> exact fun _ => rfl

theorem labels (D : ℕ) (F : SimpleGraph (Fin n)) :
    (L.logical D F).target = L.target D ∧ (L.logical D F).null = L.null ∧
    (L.logical D F).prec = L.prec := by
  cases L with
  | mk _ _ pins _ _ _ _ _ =>
    cases pins with
    | one => exact ⟨rfl,rfl,rfl⟩
    | two => exact ⟨by ext; simp [target,Mount.data,TargetData.test,TargetMenu.test,logical],rfl,rfl⟩

end Line
end Forest.Arbor
end PathPrinting
