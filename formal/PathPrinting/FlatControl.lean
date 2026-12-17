module

public import PathPrinting.FlatGuard
public import PathPrinting.FlatLaw
public import PathPrinting.FlatPaths

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Flat
open Scribe
variable {P : Pricing} {V S : Type} {r : Flat P V S} {I : S → Prop}
  {bank credit : S → ℕ} {f : S → Output V} {x : S} {m a : ℕ}

/-- Every supported branch halts without fuel exhaustion. Steps count
the start of every tick, all writes and the final machine halt. -/
structure Implements (r : Flat P V S) (x : S) (p : Output V) (m a : ℕ) : Prop where
  run_eq : ∀ k, 5*m+a ≤ k → Safe r k x m ∧ run r k x = p
  paths : ∀ z, z ∈ p.support ↔ ∃ n, Path r x z n
  cost : ∀ z n, Path r x z n → z.2 ≤ m ∧ n ≤ 5*z.2+a ∧ z.1.2.length ≤ n

theorem Checked.implements (h : Checked r I bank credit) (hv : Value r I f)
    (hi : I x) (hm : bank x ≤ m) (ha : credit x ≤ a) : Implements r x (f x) m a := by
  refine ⟨fun _ hk => h.correct hv hi hm (by omega),?_,?_⟩
  · intro z
    obtain ⟨hs,he⟩ := h.correct hv hi hm le_rfl
    rw [← he]
    exact support_iff_path hs z
  · intro z n t
    have := h.cost hi t
    omega

theorem Implements.bound {p : Output V} (h : Implements r x p m a) : p.Bound m := by
  intro z hz
  obtain ⟨n,ht⟩ := (h.paths z).mp hz
  exact (h.cost z n ht).1

end Flat

namespace Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a F B : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}

def startup (n a : ℕ) := 8*attempts n (a+2)+5

namespace Dispatch

def initial (V : Type) [Fintype V] (a F : ℕ) {B : ℕ} (m : Fin (B+1)) :
    Frame V a F B := ⟨none,Fin.last _,m,none⟩

theorem Realizes.flat (h : r.Realizes hr c) (F : ℕ) (m : Fin (B+1))
    (hm : m.val < budgetRange V) :
    Flat.Implements (r.code F B) (initial V a F m)
      (Scribe.drive r.step F none m.val) m.val (startup (Fintype.card V) a) := by
  obtain ⟨φ,hφ,h₀⟩ := stream_credit hr a c
  refine (h.checked hφ F B).implements (r.value_eq F B)
    (x := initial V a F m) hm le_rfl ?_
  simp only [initial,credit,startup]
  omega

end Dispatch
end Forest
end PathPrinting
