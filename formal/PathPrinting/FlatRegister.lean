module

public import PathPrinting.FlatControl
public import PathPrinting.FlatRename

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Flat
variable {P : Pricing} {V S T : Type} {r : Flat P V S} {I : S → Prop}
  {bank credit : S → ℕ} {f : S → Output V} {x : S} {m a : ℕ}

theorem Checked.encoded (h : Checked r I bank credit) (hv : Value r I f)
    (hi : I x) (hm : bank x ≤ m) (ha : credit x ≤ a) (e : S ↪ T) :
    Implements (Flat.recode r e) (e x) (f x) m a := by
  have h₁ : transfer e I False (e x) := by rwa [transfer_apply]
  have h₂ : transfer e bank 0 (e x) ≤ m := by rwa [transfer_apply]
  have h₃ : transfer e credit 0 (e x) ≤ a := by rwa [transfer_apply]
  simpa only [transfer_apply] using (h.recode e).implements (hv.recode e) h₁ h₂ h₃

structure Machine (P : Pricing) (V S Input : Type) where
  load : Input → S
  next : Flat P V S

end Flat

namespace Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a F B : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}

def fullBudget (n : ℕ) := powerCutoff n n (2*n^2)

theorem cutoff_full {n K M : ℕ} (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    powerCutoff n K M ≤ fullBudget n := by
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (powerRate_nonneg _)
  gcongr

abbrev Store (V : Type) [Fintype V] (a : ℕ) :=
  Register (dispatchWidth a * Nat.clog 2 (Fintype.card V))

/-- A fixed-input, read-only table with one mutable bit vector.
The loader receives only a global budget. `next` can issue a single
measurement, a uniform seed-pair draw, a move or a halt. -/
abbrev PrintMachine (V : Type) [Fintype V] (a : ℕ) :=
  Flat.Machine (Instruction V (PairSlot V a)) V (Store V a) (Fin (fullBudget (Fintype.card V)+1))

namespace Dispatch

theorem Realizes.encoded (h : r.Realizes hr c) (F : ℕ) (m : Fin (B+1))
    (hm : m.val < budgetRange V) (e : Frame V a F B ↪ Store V a) :
    Flat.Implements (Flat.recode (r.code F B) e) (e (initial V a F m))
      (Scribe.drive r.step F none m.val) m.val (startup (Fintype.card V) a) := by
  obtain ⟨φ,hφ,h₀⟩ := stream_credit hr a c
  refine (h.checked hφ F B).encoded (r.value_eq F B)
    (x := initial V a F m) hm le_rfl ?_ e
  simp only [initial,credit,startup]
  omega

def compile (r : Dispatch V a)
    (e : Live V a (Fintype.card V) (2*(Fintype.card V)^2) ↪ Store V a) :
    PrintMachine V a where
  load m := e (initial V a _ m)
  next := Flat.recode (r.code _ _) e

end Dispatch
end Forest
end PathPrinting
