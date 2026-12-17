module

public import PathPrinting.BranchIndex

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred

/-- Query-round description of a measured algorithm. Preparation can
already measure and write. A live round queries once, then applies a
finite quantum instrument to the whole address and work register.
The branch label can include discarded environment indices. Only C is
passed back as control; `none` is a permanent stop. -/
structure Press (I A H B C V : Type) [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  prepare : B → Bank I H
  normalized : ∑ b, ‖prepare b‖^2 = 1
  beginAt : B → Option C × List V
  query : C → A → H ≃ₗᵢ[ℂ] H
  split : C → B → Bank I H →ₗ[ℂ] Bank I H
  complete : ∀ s v u, ∑ b, inner ℂ (split s b v) (split s b u) = inner ℂ v u
  reply : C → B → Option C × List V
  pad : B

namespace Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)

def action : Option C → A → H ≃ₗᵢ[ℂ] H
  | some s, a => p.query s a
  | none, _ => LinearIsometryEquiv.refl ℂ H

open Classical in
def operator : Option C → B → Bank I H →ₗ[ℂ] Bank I H
  | some s, b => p.split s b
  | none, b => if b = p.pad then LinearMap.id else 0

def advance (z : Option C × List V) (b : B) : Option C × List V :=
  match z.1 with
  | none => z
  | some s => ((p.reply s b).1,z.2 ++ (p.reply s b).2)

def record : {t : ℕ} → Log B t → Option C × List V
  | 0, l => p.beginAt (l 0)
  | _+1, l => p.advance (record (older l)) (l 0)

def fetch (o : I → A) (s : Option C) (v : Bank I H) : Bank I H :=
  WithLp.toLp 2 fun i => p.action s (o i) (v i)

theorem fetch_inner (o : I → A) (s : Option C) (v u : Bank I H) :
    inner ℂ (p.fetch o s v) (p.fetch o s u) = inner ℂ v u := by
  simp [fetch,PiLp.inner_apply,LinearIsometryEquiv.inner_map_map]

theorem conserve (s : Option C) (v u : Bank I H) :
    ∑ b, inner ℂ (p.operator s b v) (p.operator s b u) = inner ℂ v u := by
  cases s with
  | some s => exact p.complete s v u
  | none =>
    classical
    rw [Finset.sum_eq_single p.pad]
    · simp [operator]
    · intro b _ hb
      simp [operator,hb]
    · simp

theorem stopped (o : I → A) (w : List V) (v : Bank I H) :
    p.fetch o none v = v ∧ p.advance (none,w) p.pad = (none,w) ∧
      p.operator none p.pad v = v ∧ ∀ b, b ≠ p.pad → p.operator none b v = 0 := by
  refine ⟨rfl,rfl,by simp [operator],fun b hb => ?_⟩
  simp [operator,hb]

end Press
end PathPrinting.Deferred
