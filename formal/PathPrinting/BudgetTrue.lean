module

public import PathPrinting.BudgetScale
public import PathPrinting.BudgetTally
public import PathPrinting.BudgetFees
public import PathPrinting.BudgetLine

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Locality Ten

/-- Parameters installed before the traversal. No walk, distance,
deficit, ambient optimum or review of a speculative run is an input. -/
structure Scheme where
  A : Kit
  P : Fin 10 → Settings
  R : Rules
  N : ℝ
  B : ℝ
  fee : ℕ

namespace Scheme

def η (C : Scheme) := lightRate C.R.q C.R.D C.R.ξ
def ζ (C : Scheme) := 1/C.N^32
def depth (C : Scheme) := Prefix.levels C.R C.A.b.n
def light (C : Scheme) := C.A.multiplier (1+(C.fee:ℝ))
def heavy (C : Scheme) := C.A.nested C.P C.B
def localFactor (C : Scheme) (n : ℕ) :=
  Real.sqrt (256*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ)

/-- A fixed graph-side analysis. The tolerance base a, the capacity
bound M, and the per-node confidence δ are proof parameters. -/
structure Sound (C : Scheme) {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (c : V → ℕ) (β μ a M δ : ℝ) : Prop where
  path : p.IsPath
  count : DeletionCount p β
  positive : 0 < β
  density : 0 < μ
  unit : μ ≤ 1
  quota_eq : C.R.q = quota μ C.R.γ
  gamma : C.R.γ ≤ β/(32+33*β)
  size : Fintype.card V ≤ C.A.b.n
  capacity : Capacity G c
  mass : OnePin.mass (cut G s (weight c)) ≤ M
  risk : 0 < δ
  fit : C.A.Fits C.R M (δ/3/2/2)
  plan : Plan C.P C.A.b.n C.N a C.R.reach M (δ/3)
  room : Room (Fintype.card V) C.N a C.R.reach C.R.γ C.η
  large : 1 < C.N
  gap : 5*C.ζ ≤ C.η
  orientation : C.A.P.θ ≤ C.R.γ*C.ζ/4096
  scale : 256*C.R.reach*theta C.N a 0 ≤ C.A.P.θ
  nonneg : 0 ≤ C.B
  limit : (C.depth:ℝ)*(C.light*C.localFactor (Fintype.card V)+C.heavy/C.N^14) ≤ C.B

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ : ℝ} {C : Scheme}

def ordinaryAt (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (v : Visit V) :=
  gauge G c v.src v.dst v.width C.R.reach C.A.P.θ

def reserveAt (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (a : ℝ) (v : Visit V) :=
  potential C.N (gauges G c v.src v.dst v.width C.R.reach C.N a)

theorem light_nonneg (C : Scheme) : 0 ≤ C.light := C.A.multiplier_nonneg (by positivity)

namespace Sound
variable (h : C.Sound p c β μ a M δ)
include h

theorem heavy_nonneg : 0 ≤ C.heavy := C.A.nested_nonneg _ h.nonneg

theorem cutoff : 0 < C.ζ ∧ C.ζ < 1 ∧ C.ζ < C.η := by
  have hn := one_lt_pow₀ h.large (by decide : (32:ℕ) ≠ 0)
  have hz : 0 < C.ζ := one_div_pos.mpr (zero_lt_one.trans hn)
  exact ⟨hz,(div_lt_iff₀ (zero_lt_one.trans hn)).mpr (by simpa using hn),by linarith [h.gap]⟩

theorem balance : 0 < margin C.R.q C.R.γ ∧ margin C.R.q C.R.γ ≤ 1 := by
  have hg := h.fit.fixed.fit.gamma
  have hq := h.fit.fixed.fit.quota_pos
  have hq' : C.R.q ≤ 1 := by
    rw [h.quota_eq,quota]
    have := mul_le_of_le_one_left hg.le h.unit
    linarith [h.fit.fixed.fit.unit]
  have hs : C.R.γ^2 ≤ 1 := by nlinarith [h.fit.fixed.fit.unit]
  unfold margin
  exact ⟨by positivity,by nlinarith [mul_le_of_le_one_right hq.le hs]⟩

theorem length (hw : Witness w μ) : w.length ≤ C.A.b.n := by
  classical
  have hp := (Walk.isPath_def w).mp (w.isPath_of_length_eq_dist hw.1)
  have hl := (List.toFinset_card_of_nodup hp).symm.le.trans (Finset.card_le_univ _)
  rw [Walk.length_support] at hl
  exact (Nat.le_succ _).trans (hl.trans h.size)

end Sound
end Scheme

structure TrueCall {V : Type} [Fintype V] (G : SimpleGraph V) (s t : V) {D : SimpleGraph V}
    {x y : V} (w : D.Walk x y) (μ : ℝ) : Prop where
  sub : D ≤ G
  witness : Witness w μ
  ambient : ∃ o : G.Walk s t, o.length = G.dist s t ∧ (w.mapLe sub).IsSubwalk o

namespace TrueCall
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {w : D.Walk x y} {μ : ℝ}

theorem source (h : TrueCall G s t w μ) : G.Reachable s x := by
  obtain ⟨_,_,l,_,_⟩ := h.ambient
  exact l.reachable

theorem removed (h : TrueCall G s t w μ) {F : SimpleGraph V}
    (hd : F ≤ D) {q : F.Walk x y} (he : q.mapLe hd = w) (hq : Witness q μ) :
    TrueCall G s t q μ := by
  obtain ⟨o,ho,hwo⟩ := h.ambient
  refine ⟨hd.trans h.sub,hq,o,ho,?_⟩
  have hc {u v : V} (l : F.Walk u v) : (l.mapLe hd).mapLe h.sub = l.mapLe (hd.trans h.sub) := by
    induction l with
    | nil => rfl
    | cons h t ih => simp [Walk.mapLe,ih]
  rw [← hc,he]
  exact hwo

end TrueCall
end PathPrinting.Electrical
