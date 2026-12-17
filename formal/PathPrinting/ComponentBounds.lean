module

public import PathPrinting.ComponentStages
public import PathPrinting.LocalMeter
public import PathPrinting.FilterScene

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph CutPlan Schedule
variable {V : Type} [Fintype V] {G F : SimpleGraph V} {s t : V} {r L M : ℕ}
  {Q : CutPlan G} {A : Search F} {c : V → ℕ}

def componentLimit (H M : ℕ) := 131072 * Real.sqrt ((H:ℝ)*M)

/-- Each site carries the actual format of its filter and edge predicate,
even for a request made with erroneous estimates or a malformed stack. -/
structure Site (Q : CutPlan G) (c : V → ℕ) (A : Search F) where
  raw : ℕ
  σ : Q.Seeds
  source : Q.Source σ
  scene : Q.Scene σ raw F A.P
  capacity : A.c = c
  height : A.b = Nat.clog 2 (Q.H (min raw Q.m))
  last : A.K = componentIndex (Fintype.card V) A.b (∑ v, c v)

def Site.level (j : Site Q c A) : Fin (Q.m+1) :=
  ⟨min j.raw Q.m, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem Site.subgraph (j : Site Q c A) : F ≤ G := j.scene.subgraph

def CutPlan.Meter.site (D : Meter Q r L) (i : ℕ) (F : SimpleGraph V) (x : V)
    (P : Sym2 V → Bool) (hs : Q.Source D.σ) (hf : Q.Scene D.σ i F P) :
    Site Q D.c (D.device i F x P) :=
  ⟨i,D.σ,hs,hf,rfl,rfl,rfl⟩

theorem Site.clocks (j : Site Q c A) (hh : 0 < Q.H j.level)
    (hu : 0 < ∑ v, c v) (hm : ∑ v, c v ≤ M) :
    A.ClocksWithin (componentLimit (Q.H j.level) M) := by
  apply A.clocksWithin
  rw [j.last,j.height]
  exact componentIndex_long _ hh hu hm

theorem scheme_height_pos (p : G.Walk s t) (T a i : ℕ) : 0 < (scheme p T a).H i := by
  simp only [CutPlan.H,scheme,scale]
  positivity

/-- Includes levels supplied by malformed frames and every label of
every menu. Neither safety of the seeds nor diameter is assumed. -/
theorem CutPlan.Meter.device_clocks {p : G.Walk s t} {T a : ℕ}
    (D : Meter (scheme p T a) r L) (i : ℕ) (F : SimpleGraph V) (x : V)
    (P : Sym2 V → Bool) (hu : 0 < ∑ v, D.c v) (hm : ∑ v, D.c v ≤ M) :
    let Q := scheme p T a
    (D.device i F x P).ClocksWithin (componentLimit (Q.H (min i Q.m)) M) := by
  intro Q
  apply Search.clocksWithin
  exact componentIndex_long (Fintype.card V) (scheme_height_pos p T a (min i Q.m)) hu hm

def terminalIndex (n : ℕ) := Terminal.clockCap n (2*n^2)
def terminalLimit (n : ℕ) := 128 * Real.sqrt ((n:ℝ)*((2*n^2:ℕ):ℝ))

theorem terminalIndex_bound {n : ℕ} (hn : 0 < n) (j : Index (terminalIndex n)) :
    (tick j.1 : ℝ) ≤ terminalLimit n := by
  have hl : tick j.1 ≤ tick (terminalIndex n) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ (Nat.le_of_lt_succ j.1.isLt))
  exact (Nat.cast_le.mpr hl).trans (Terminal.caps n (2*n^2) hn (by positivity)).2.2.2

end PathPrinting.Forest
