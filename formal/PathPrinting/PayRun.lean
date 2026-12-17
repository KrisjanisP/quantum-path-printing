module

public import PathPrinting.PayRoot
public import PathPrinting.InstallRoot

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid SimpleGraph

variable {A : Type} {p : Paid A} {m : ℕ} {P : A → Prop} {T ε : ℝ}

theorem Paid.Bound.stretch (h : Bound p m) (k : ℕ) : Bound (Paid.stretch k p) (k*m) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact Nat.mul_le_mul_left k (h a ha)

theorem Paid.Meets.stretch (h : Meets p P T ε) (k : ℕ) :
    Meets (Paid.stretch k p) P (k*T) ε := by
  unfold Meets Paid.stretch Confidence.miss
  rw [PMF.toOuterMeasure_map_apply]
  apply le_trans _ h
  apply Confidence.miss_mono
  rintro ⟨a,t⟩ ⟨ha,ht⟩
  refine ⟨ha,?_⟩
  change ((k*t:ℕ):ℝ) ≤ k*T
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

namespace Electrical
open Ten

/-- The virtual invoice carries no draw or test tariff. A unit is
reserved on every dry emission for the private verifier. -/
def driver (R : Rules) (g n : ℕ) := install R g n 0 0 1
def exchange (n : ℕ) : ℕ := (size n)^20+1
def ceiling (n K : ℕ) (M : ℝ) := exchange n * ⌈quote n 0 0 1 K M⌉₊
def successPrice (n d : ℕ) (W : ℝ) := exchange n * quote n 0 0 1 d W

namespace Scheme
variable {V I S : Type} [Fintype V] {G : SimpleGraph V} {c : V → ℕ}

/-- Abstract over the continuation state. `none` is the pending
source write, whether the machine uses a loader or a data stack. -/
abbrev TimedState (G : SimpleGraph V) (c : V → ℕ) (S : Type) :=
  Scribe.Timed (Shot G c) V (Option S)

def launch (C : Scheme) (r : TimedState G c S) (n K : ℕ) (M : ℝ) :=
  Scribe.execute r (Script.fuel (2*C.depth)+1) none
    (exchange n*C.deadline (1/256) (Fintype.card V) K M)

variable [DecidableEq V] {s t : V} {slots : List I} {read : Fetch V I} {n K : ℕ}
  {M W α : ℝ} {C : Scheme} {r : TimedState G c S}

/-- A fixed graph and supplied access data may determine the recipe.
All deadline choices use that same recipe and the same frame guard. -/
structure Implements (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (s t : V)
    (slots : List I) (read : Fetch V I) (n : ℕ) (r : TimedState G c S) : Prop where
  within : ∀ x m, (r x m).Within m
  law : ∀ K M, C.launch r n K M =
    stretch (exchange n) (C.program (1/256) G c s t slots read K M)

theorem Implements.service (h : C.Implements G c s t slots read n r)
    (hs : Service C G c s t slots read K M (quote n 0 0 1 K M)
      (quote n 0 0 1 (G.dist s t) W) ((n:ℝ)^(-α))) :
    Bound (C.launch r n K M) (ceiling n K M) ∧
      Meets (C.launch r n K M) (Forest.Printed G s t) (successPrice n (G.dist s t) W)
        ((n:ℝ)^(-α)) := by
  rw [h.law]
  exact ⟨hs.1.stretch _,hs.2.stretch _⟩

end Scheme
end Electrical
end PathPrinting
