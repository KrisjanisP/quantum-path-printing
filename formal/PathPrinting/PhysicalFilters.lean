module

public import PathPrinting.AddressScene
public import PathPrinting.CutBudget
public import PathPrinting.TargetBits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical SeedWalk SimpleGraph Hash
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

/-- The mutable fields depend on the vertex type, the exponent and
the current scale. No graph, route, embedding or permutation is stored. -/
abbrev FilterData (V : Type) [Fintype V] (a T : ℕ) :=
  let n := Fintype.card V
  let j := baseLog n
  Option (Coins (halfSeed n) (spacing (2^j)) (listSize n a) ×
    (Fin (listSize n a) → Fin ((startLog n a T+j-1)/j+1)) × Option (Sym2 V))

abbrev AccessData (V : Type) [Fintype V] (a T : ℕ) :=
  FilterData V a T × TargetData V (Direction.width (Fintype.card V))

def accessWidth (a : ℕ) := CutPlan.policyWidth a + 80

def FilterData.accept (hu : 0 < Nat.clog 2 (Fintype.card V)) {T : ℕ}
    (d : FilterData V a T) (x y : V) : Bool := by
  classical
  let n := Fintype.card V
  let e := (tapeLayouts n hu).1
  let f := edgeLabels V (hashBits n) (by unfold hashBits n; omega)
  let h := scale (startLog n a T) (baseLog n)
  exact match d with
  | none => true
  | some (w,L,skip) =>
    !(List.finRange (listSize n a)).any (fun k =>
      decide ((ranks _ (Hash.hash (seeds e w k) (f s(x,y)))).val < 2^hashBits n / h (L k))) &&
        decide (some s(x,y) ≠ skip)

def EdgeMenu.data : EdgeMenu p a T → FilterData V a (T.getD 0)
  | .all => none
  | .filtered D => D.data

theorem EdgeMenu.accept (m : EdgeMenu p a T) (hu : 0 < Nat.clog 2 (Fintype.card V)) :
    FilterData.accept hu m.data = m.keep := by
  cases m with
  | all => rfl
  | @filtered u D =>
    have he : D.packing = (tapeLayouts (Fintype.card V) hu).1 := eq_of_heq (D.standard hu)
    funext x y
    simp only [data,FilterData.accept,keep,CutPlan.Policy.keep,he]
    rcases D.data with _ | ⟨w,L,r⟩ <;> rfl

theorem Search.TaskShape.menu_labels {r : ℕ} {A : Search G} {q : LabelTask V r}
    {f : V ↪ Bits r} (h : A.TaskShape f q) (b : Fin (2^r+1)) :
    (h.menu b).labels f = f := by
  cases h with
  | lookup _ _ k =>
    by_cases hk : k < 2^r <;> simp [menu,hk,TargetMenu.labels]
  | _ => rfl

theorem ClockReading.target_labels (z : ClockReading p a c T X μ w) :
    z.target.labels (vertexLabels V) = vertexLabels V := by
  cases z with
  | test l i =>
    rcases i with t | ⟨i,⟨e,x,y⟩ | ⟨j,f,x,y⟩⟩ <;> rfl
  | label l q i h =>
    rcases i with t | ⟨i,j⟩
    · rfl
    · exact h.menu_labels j
  | _ => rfl

def ClockReading.fields (z : ClockReading p a c T X μ w) : AccessData V a (T.getD 0) :=
  (z.edges.data,z.target.data)

theorem ClockReading.fields_eq (z : ClockReading p a c T X μ w)
    (hu : 0 < Nat.clog 2 (Fintype.card V)) :
    FilterData.accept hu z.fields.1 = z.edges.keep ∧
      TargetData.test c (vertexLabels V) z.fields.2 = z.target.test c := by
  have h := z.target.data_test c (vertexLabels V)
  rw [z.target_labels] at h
  exact ⟨z.edges.accept hu,h⟩

theorem access_card (p : G.Walk s t) (T a : ℕ)
    (ht : T ≤ 8*Fintype.card V) (ha : a+17 ≤ Nat.clog 2 (Fintype.card V)) :
    Fintype.card (AccessData V a T) ≤ 2^(accessWidth a * Nat.clog 2 (Fintype.card V)) := by
  rw [Fintype.card_prod,accessWidth,Nat.add_mul,pow_add]
  exact Nat.mul_le_mul (CutPlan.policy_card p T a ht ha) (targetData_card V (by omega))

end PathPrinting.Forest
