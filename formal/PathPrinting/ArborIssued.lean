module

public import PathPrinting.ArborBorn
public import PathPrinting.ArborClock

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Terminal
open scoped GraphFlow

inductive Order (n a : ℕ) : Type → Type 1 where
  | save (w : ℕ) : Order n a Unit
  | flip : Order n a (Symbol (Fin n) (a+2))
  | walk {X : Type} (L : Line n a X) : Order n a X

variable {n a : ℕ} (b : Setup (Fin n)) (D : ℕ)
abbrev Address (b : Setup (Fin n)) (D a : ℕ) := Op b (seats n D) (a+2)

/-- Every field, including the selected sign, precision and returned
endpoint format, is determined before consulting the supplied oracle. -/
def order : (i : Address b D a) → Order n a (Output i)
  | .reserve w => .save w
  | .draw => .flip
  | .scale i j => .walk ⟨0,none,.two b.s b.t j.2,dyadic i,Schedule.tick j.1,10,
      fun _ => true,false⟩
  | .root T z j => .walk ⟨T,rootWord T z,.two b.s b.t j.2,T,Schedule.tick j.1,10,
      fun _ => true,false⟩
  | .pin u d x g i =>
      let Q := base b (seats n D) u
      .walk ⟨u.T,filterWord u d,.one x (if i.2 then g else (none,none)),Q.H,
        ComponentTest.atClock i,11,fun _ => true,false⟩
  | .pair u i j h x y =>
      let Q := base b (seats n D) u
      .walk ⟨u.T,filterWord u .unchanged,.two x y true,Q.size j h,longClock i,17,
        fun _ => true,false⟩
  | .flag u i => .walk ⟨u.T,filterWord u .unchanged,.two i.2.2.1 i.2.2.2 true,
      2^i.2.1.val,longClock i.1,17,wires,none⟩

def Order.Sound (G : SimpleGraph (Fin n)) (D : ℕ) (hu : 0 < digits n) :
    {X : Type} → Order n a X → PMF X → ℕ → Prop
  | _, .save v, μ, w => μ = PMF.pure () ∧ w = v
  | _, .flip, μ, w => μ = fairPair (population n) a ∧ w = 0
  | _, .walk L, μ, w => L.Correct G D μ w hu

theorem log_eq {h : ℕ} (hh : ∃ q : ℕ, h = 2^q) : h = 2^Nat.log 2 h := by
  obtain ⟨q,rfl⟩ := hh
  rw [Nat.log_pow (by decide : 1 < 2)]

theorem field_le (G : SimpleGraph (Fin n)) (u : Site (Fin n) a) (d : Extra (Fin n) a) :
    field b G u d ≤ G := by
  cases d with
  | unchanged => exact G.deleteEdges_le _
  | cut | skip => exact le_trans (SimpleGraph.deleteEdges_le _) (G.deleteEdges_le _)

theorem flag_law (G : SimpleGraph (Fin n)) (u : Site (Fin n) (a+2))
    (i : (base b (seats n D) u).Row) :
    let F := field b G u .unchanged
    let L : Line n a (Flag (Fin n)) := ⟨u.T,filterWord u .unchanged,
      .two i.2.2.1 i.2.2.2 true,2^i.2.1.val,longClock i.1,17,wires,none⟩
    (L.logical D F).Realizes (longClock i.1) (observe G (.flag u i : Address b D a))
      (debit (.flag u i : Address b D a)) := by
  intro F L
  let Q := atSite b G (seats n D) u (fun _ => false)
  have hr := Q.rowReadout_law i
  refine ⟨hr.1,?_,rfl⟩
  have he : (L.logical D F).read (longClock i.1) =
      Option.map Search.wire ∘ (Q.rowReadout i).read (longClock i.1) := by
    funext y
    let zero := Slots.zeroAncillas (Slots.precisionBits (longClock i.1) 17)
      (Slots.precisionStages (longClock i.1) 17)
    change onBlank zero (fun j => wires (((Q.rowReadout i).tag j).map Subtype.val)) none y =
      Option.map Search.wire (onBlank zero (Q.rowReadout i).tag none y)
    unfold onBlank
    split
    · exact wires_eq _
    · rfl
  rw [he]
  exact hr.2.1.map hr.1 (Option.map Search.wire)

end PathPrinting.Forest.Arbor
