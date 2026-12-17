module

public import PathPrinting.CounterMean
public import PathPrinting.AllNodes
public import PathPrinting.ChanceBudget
public import PathPrinting.TwoTapes

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

/-- A statement about fixed random words and the exact hierarchy.
Acceptance by a finite-precision rehearsal is a separate event. -/
def CutPlan.Viable (Q : CutPlan G) (σ : Q.Seeds) {r L : ℕ} (f : V ↪ Bits r)
    (c : V → ℕ) (τ : Fin L → Seed r) (T : ℕ) : Prop :=
  Q.rootOK σ ∧ Q.Safe σ ∧ Q.Tagged σ f c τ ∧ Q.fullCounter σ ≤ Q.N^12*T

def CutPlan.Accepts (Q : CutPlan G) (σ : Q.Seeds) (T : ℕ) : Prop :=
  Q.rootOK σ ∧ Q.fullCounter σ ≤ Q.N^12*T

def CutPlan.Unsafe (Q : CutPlan G) (σ : Q.Seeds) {r L : ℕ} (f : V ↪ Bits r)
    (c : V → ℕ) (τ : Fin L → Seed r) : Prop :=
  Q.rootOK σ ∧ (¬ Q.Safe σ ∨ ¬ Q.Tagged σ f c τ)

theorem scheme_decreases (p : G.Walk s t) (T a : ℕ) :
    let Q := scheme p T a
    ∀ i < Q.m, Q.h (i+1) ≤ Q.h i := by
  intro Q i _
  change scale _ _ (i+1) ≤ scale _ _ i
  unfold scale
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.le_succ i)) _

theorem counter_over {B : Type} [Fintype B] [Nonempty B]
    (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) (hv : (scheme p T a).Valid)
    {u z stride : ℕ} (e : Torus u ≃ Seed (scheme p T a).r × Bits z) :
    let Q := scheme p T a
    chance {w : Coins u stride Q.L × B | Q.N^12*T < Q.fullCounter (seeds e w.1)} ≤ 1/16 := by
  intro Q
  let b : ℝ := ((Q.N^12*T:ℕ):ℝ)
  have hb : 0 < b := by
    have hN : 0 < Q.N := lt_of_lt_of_le (by decide) hv.base
    unfold b
    positivity
  have hm : avg (fun w : Coins u stride Q.L => Q.envelope (seeds e w)) ≤ b/16 := by
    rw [Q.mean_envelope e hv,le_div_iff₀ (by norm_num),mul_comm]
    unfold b
    exact_mod_cast CutPlan.scheme_mean p hp T a hT hl hu hn
  have ho := chance_over (B := B) _ b hb (fun _ => Q.envelope_nonneg _) hm
  let _ : MeasurableSpace (Coins u stride Q.L × B) := ⊤
  apply (MeasureTheory.measureReal_mono ?_).trans ho
  intro w hw
  exact lt_of_lt_of_le (Nat.cast_lt.mpr hw)
    (Q.fullCounter_le (seeds e w.1) hv (scheme_decreases p T a))

/-- Unconditional lower bound, including root rejection. Markov is
applied before conditioning and no independence of hash positions or
of the three events on the cut word is required. -/
theorem viable_for (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T a
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n a
    ∀ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
      (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
      7/8 - 2/(n:ℝ)^a ≤ chance {ω : Ω | Q.Viable (seeds e ω.1) f c (seeds g ω.2) T} ∧
      7/8 ≤ chance {ω : Ω | Q.Accepts (seeds e ω.1) T} ∧
      chance {ω : Ω | Q.Unsafe (seeds e ω.1) f c (seeds g ω.2)} ≤ 2/(n:ℝ)^a := by
  intro n Q u w r Ω e g
  obtain ⟨hv,_,_,hall⟩ := two_for hG p hp T a hl hu hn c hc hw f
  obtain ⟨hs,he⟩ := hall e g
  let S := {ω : Ω | Q.rootOK (seeds e ω.1)}
  let E := {ω : Ω | ¬ Q.Safe (seeds e ω.1) ∨ ¬ Q.Tagged (seeds e ω.1) f c (seeds g ω.2)}
  let F := {ω : Ω | Q.N^12*T < Q.fullCounter (seeds e ω.1)}
  have hf : chance F ≤ 1/16 := counter_over p hp T a hT hl hu hn hv e
  have hs' : 15/16 ≤ chance S := hs
  refine ⟨?_,?_,chance_uncondition S E _ (by linarith) he⟩
  · have h := chance_ready S E F (2/(n:ℝ)^a) hs he hf
    simpa only [S,E,F,Set.mem_ofPred_eq,not_or,not_not,not_lt,and_assoc,CutPlan.Viable] using h
  · have h := chance_ready S ∅ F 0 hs (by simp [chance_eq]) hf
    simpa [S,F,CutPlan.Accepts] using h


theorem viable_tapes (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T a
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n a
    ∃ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
      (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
      7/8 - 2/(n:ℝ)^a ≤ chance {ω : Ω | Q.Viable (seeds e ω.1) f c (seeds g ω.2) T} ∧
      7/8 ≤ chance {ω : Ω | Q.Accepts (seeds e ω.1) T} ∧
      chance {ω : Ω | Q.Unsafe (seeds e ω.1) f c (seeds g ω.2)} ≤ 2/(n:ℝ)^a := by
  intro n Q u w r Ω
  obtain ⟨_,_,_,e,g,_⟩ := two_tapes hG p hp T a hl hu hn c hc hw f
  exact ⟨e,g,viable_for hG p hp T a hT hl hu hn c hc hw f e g⟩

end PathPrinting.Forest
