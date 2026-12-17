module

public import PathPrinting.StopValue
public import PathPrinting.StopBits
public import PathPrinting.FlatIndex
public import PathPrinting.FlatCompile

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}

abbrev ScaleInput (n : ℕ) := Fin (n+1) × Fin (fullBudget n+1)

abbrev ScaleMachine (V : Type) [Fintype V] (a : ℕ) :=
  Flat.Machine (Instruction V (PairSlot V a)) V (Store V a) (ScaleInput (Fintype.card V))

abbrev ScaleKey (V : Type) [Fintype V] (a : ℕ) :=
  (Fin (Fintype.card V+1) × Dispatch.Live V a (Fintype.card V) (2*(Fintype.card V)^2)) ↪
    Store V a

/-- Load K separately from the deadline. The first coordinate is
preserved through every continuation, including measurement replies. -/
def Dispatch.withScale (r : Dispatch V a) (e : ScaleKey V a) : ScaleMachine V a where
  load u := e (u.1,Dispatch.initial V a _ u.2)
  next := Flat.recode (Flat.indexed (fun K : Fin (Fintype.card V+1) =>
    r.stopAt (overScale K.val) _ _)) e

theorem Dispatch.reject_encoded (r : Dispatch V a) (e : ScaleKey V a)
    (K : Fin (Fintype.card V+1)) (i : ScaleSlot (Fintype.card V)) (d : Desk V i.val (a+2))
    (k : Fin (streamFuel (Fintype.card V)+1)) (b : Fin (fullBudget (Fintype.card V)+1))
    (hi : 8*K.val < i.val) :
    (r.withScale e).next (e (K,⟨some ⟨i,d⟩,k,b,none⟩)) = .halt (some false) 0 := by
  simp only [withScale,Flat.recode_apply,Flat.indexed,stopAt,(overScale_iff K.val i d).mpr hi,
    ↓reduceIte,Flat.relocate]

def ScaleCompiled (R : ScaleMachine V a) (hr : G.Reachable s t) (c : V → ℕ) :=
  let n := Fintype.card V
  ∀ K : Fin (n+1), ∀ m : Fin (fullBudget n+1),
    Flat.Implements R.next (R.load (K,m))
      ((Scribe.veto (overScale K.val) (streamStep hr a c)).limited (streamFuel n) none m.val)
        m.val (startup n a)

theorem Dispatch.Realizes.scale_compiled (h : r.Realizes hr c)
    (hu : 20 ≤ Nat.clog 2 (Fintype.card V)) (e : ScaleKey V a) :
    ScaleCompiled (r.withScale e) hr c := by
  intro K m
  have hm : m.val < budgetRange V :=
    (Nat.le_of_lt_succ m.isLt).trans_lt (powerCutoff_bits hu le_rfl le_rfl)
  obtain ⟨φ,hφ,h₀⟩ := stream_credit hr a c
  let n := Fintype.card V
  have h₁ := fun j : Fin (n+1) =>
    h.stop_checked hφ (overScale j.val) (streamFuel n) (fullBudget n)
  have h₂ := fun j : Fin (n+1) =>
    h.stop_value (overScale j.val) (streamFuel n) (fullBudget n)
  refine Flat.indexed_encoded h₁ h₂ (x := initial V a (streamFuel n) m) hm le_rfl ?_ e K
  simp only [initial,credit,startup]
  omega

theorem scale_machine (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (hn : 2 ≤ Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ (r : Dispatch V a) (e : ScaleKey V a), r.Realizes hr c ∧
      ScaleCompiled (r.withScale e) hr c := by
  obtain ⟨r,h⟩ := dispatcher hr a c hn ha
  obtain ⟨e⟩ := Dispatch.indexed_bits (Classical.choice hr) a _ _ ha le_rfl le_rfl
  exact ⟨r,e,h,h.scale_compiled (by omega) e⟩

end PathPrinting.Forest
