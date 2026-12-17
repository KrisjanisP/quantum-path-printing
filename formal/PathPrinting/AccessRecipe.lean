module

public import PathPrinting.PhysicalFilters
public import PathPrinting.PhysicalMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical
open scoped GraphFlow
variable {V S X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w j u : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  {P : Ports G j} {label : V ↪ Word u}

/-- Every issuing register uses the same two predicate interpreters.
The fields may change between calls; their types do not mention the
input graph, and both evaluations are independent of its adjacency. -/
def ClockCommand.Filtered (hu : 0 < Nat.clog 2 (Fintype.card V)) (j : ℕ) :
    (q : ClockCommand p a c T S) → q.ModuleAt j → Prop
  | .read z _, b =>
    let keep := FilterData.accept hu z.fields.1
    let mark := TargetData.test c (vertexLabels V) z.fields.2
    b.deck.face.Uses keep mark ∧ Adapter.Keeps G z.readout.G keep ∧
      {x | mark x = true} = z.readout.target
  | _, _ => True

theorem ClockCommand.Installed.filtered {q : ClockCommand p a c T S} {b : q.ModuleAt j}
    (h : q.Installed P label b) (hu : 4 ≤ Nat.clog 2 (Fintype.card V)) :
    q.Filtered (by omega) j b := by
  cases q with
  | read z next =>
    change z.Device j at b
    change b.Valid P label at h
    obtain ⟨he,ht⟩ := z.fields_eq (by omega)
    simp only [Filtered,he,ht]
    exact ⟨h.masks,z.keeps hu,z.target_eq⟩
  | _ => trivial

theorem ClockProgram.Fitted.filters {C : ClockProgram p a c} {E : C.Devices j}
    {label : V ↪ Word (Nat.clog 2 (Fintype.card V))} (h : C.Fitted P label E)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (x : Store V a) :
    let u := Nat.clog 2 (Fintype.card V)
    let T := (storedScale C.key x).getD 0
    (C.code x).Filtered (by omega) j (E x) ∧
      Fintype.card (AccessData V (a+5) T) ≤ 2^(accessWidth (a+5)*u) :=
  ⟨(h x).filtered (by omega),access_card p _ _ (storedScale_le C.key x) (by omega)⟩

end PathPrinting.Forest
