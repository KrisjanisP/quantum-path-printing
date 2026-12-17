module

public import PathPrinting.BlindWalk
public import PathPrinting.MonoRate
public import PathPrinting.Timeout

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {K M : ℕ}

def powerCutoff (n K M : ℕ) := ⌈powerRate n * Real.sqrt ((K:ℝ)*M)⌉₊

/-- `none` is an abort, with no assertion about partial output.
The cap is global; `Paid.timeout_seq` passes the residual budget to
the continuation, without consulting the second law on timeout. -/
def forestProgram (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :
    Paid (Option (List V)) :=
  let n := Fintype.card V
  if h : 0 < Nat.clog 2 n then
    let b := tapeLayouts n h
    Paid.timeout (forestLaw hr a c (vertexLabels V) b.1 b.2) (powerCutoff n K M)
  else Paid.ret none

def ShortestOutput (G : SimpleGraph V) (s t : V) (o : Option (List V)) : Prop :=
  ∃ p : G.Walk s t, p.IsPath ∧ p.length = G.dist s t ∧ o = some p.support

theorem forestProgram_cap (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :
    Paid.Bound (forestProgram hr a c K M) (powerCutoff (Fintype.card V) K M) := by
  simp only [forestProgram]
  split
  · exact Paid.timeout_cap _ _
  · exact Paid.ret_bound _ _

theorem powerCutoff_le (n K M : ℕ) (hn : 1 ≤ Nat.clog 2 n) :
    (powerCutoff n K M:ℝ) ≤
      10^45 * (4*(Nat.clog 2 n:ℝ))^72 * Real.sqrt ((K:ℝ)*M) + 1 := by
  have h := mul_nonneg (powerRate_nonneg n) (Real.sqrt_nonneg ((K:ℝ)*M))
  exact (Nat.ceil_lt_add_one h).le.trans
    (add_le_add (mul_le_mul_of_nonneg_right (powerRate_le n hn) (Real.sqrt_nonneg _)) le_rfl)

theorem cutoff_shortest {c : V → ℕ} {a : ℕ} {law : Paid (List V)}
    (p : G.Walk s t) (hp : p.IsPath) (hd : p.length = G.dist s t)
    (hk : G.dist s t ≤ K) (hm : volume G s c ≤ M)
    (hg : Paid.Meets law (· = p.support)
      (powerRate (Fintype.card V) * Real.sqrt ((p.length:ℝ)*volume G s c))
      (1/(Fintype.card V:ℝ)^a)) :
    let n := Fintype.card V
    Paid.Meets (law.timeout (powerCutoff n K M)) (ShortestOutput G s t)
      (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  intro n
  have hmax : powerRate n * Real.sqrt ((p.length:ℝ)*volume G s c) ≤ powerCutoff n K M := by
    apply le_trans _ (Nat.le_ceil _)
    apply mul_le_mul_of_nonneg_left _ (powerRate_nonneg n)
    rw [hd]
    gcongr
  refine (hg.timeout hmax).weaken ?_ (by rw [hd]) le_rfl
  rintro o ⟨w,ho,rfl⟩
  exact ⟨p,hp,hd,ho⟩

/-- A forest printing guarantee in the controlled-power model. The law
gets the connectivity promise and upper bounds, not a path, its length,
or the source volume. This theorem does not cost classical processing,
the circuit for one walk step, or the combined workspace. -/
theorem forest_power (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (a : ℕ) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : G.dist s t ≤ K) (hm : volume G s c ≤ M) :
    let n := Fintype.card V
    let law := forestProgram hr a c K M
    Paid.Bound law (powerCutoff n K M) ∧
      Paid.Meets law (ShortestOutput G s t)
        (powerRate n * Real.sqrt ((G.dist s t:ℝ)*volume G s c)) (1/(n:ℝ)^a) := by
  intro n law
  refine ⟨forestProgram_cap hr a c K M,?_⟩
  have hn : 0 < Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  have hpath := p.isPath_of_length_eq_dist hp
  let b := tapeLayouts n hn
  have hg := forestLaw_good hG hr hne c hc hports hw a ha (vertexLabels V) b.1 b.2 p hpath
  simp only [law,forestProgram,dite_eq_left hn]
  exact cutoff_shortest p hpath hp hk hm hg

end PathPrinting.Forest
