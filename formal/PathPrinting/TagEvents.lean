module

public import PathPrinting.Direction
public import PathPrinting.Width
public import PathPrinting.Spaced

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Direction

open Hash SeedWalk
variable {r L : ℕ} (T : Direction r)

/-- This threshold uses the unknown forward mass and is for analysis only. -/
def low := 2^(widthExp r (8*T.forward)).val

def lucky (j : Fin (r+1)) :=
  goodSeeds T.V (gridEligible T.F T.c T.rank T.low) (gridBucket T.c T.rank (2^j.val))

def bad (j : Fin (r+1)) : Finset (Seed r) :=
  if 0 < T.forward ∧ 64*2^j.val*T.volume ≤ 2^r then (T.lucky j)ᶜ else ∅

def Covered (σ : Fin L → Seed r) : Prop :=
  ∀ j, ∃ i, σ i ∉ T.bad j

lemma low_spec (hv : T.Valid) (hf : 0 < T.forward) :
    2^r ≤ 16*T.low*T.forward ∧ 8*T.low*T.forward ≤ 2^r := by
  have hr : 8*T.forward ≤ 2^r := by have := hv.room; have := T.forward_le hv; omega
  obtain ⟨hl,hu⟩ := width_spec r _ (by omega) hr
  unfold low
  constructor <;> nlinarith

lemma chosen_spec (hv : T.Valid) {d U D : ℕ} (hd : T.Estimates d U D) :
    let w := 2^(widthExp r (64*U)).val
    64*w*T.volume ≤ 2^r ∧ 2^r ≤ 128*w*U := by
  have hp := hd.pos
  have hl := hd.sub.trans hd.lower
  have hr : 64*U ≤ 2^r := by have := hv.room; have := hd.upper; omega
  obtain ⟨h1,h2⟩ := width_spec r _ (by omega) hr
  dsimp only
  constructor
  · nlinarith [Nat.mul_le_mul_right (64 * 2^(widthExp r (64*U)).val) hd.lower]
  · nlinarith

lemma bad_density (hv : T.Valid) (j : Fin (r+1)) : density (T.bad j) ≤ 19/20 := by
  classical
  rw [bad]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := T.low_spec hv h.1
    have hp : (1:ℝ)/20 ≤ density (T.lucky j) :=
      grid_isolated_seed_fraction hv.bits T.V T.F hv.subset T.c hv.positive T.rank
        T.low (2^j.val) (by unfold low; positivity) (by positivity) hl hu h.2
    have hc : (0:ℝ) < Fintype.card (Seed r) := by positivity
    unfold density at *
    rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),sub_div,div_self hc.ne']
    linarith
  · norm_num [density]

lemma lucky_of_covered (hv : T.Valid) {σ : Fin L → Seed r} (h : T.Covered σ)
    {d U D : ℕ} (hd : T.Estimates d U D) (hf : 0 < T.forward) :
    ∃ i, σ i ∈ T.lucky (widthExp r (64*U)) := by
  classical
  obtain ⟨i,hi⟩ := h (widthExp r (64*U))
  rw [bad,ite_eq_left ⟨hf,(T.chosen_spec hv hd).1⟩,Finset.mem_compl,not_not] at hi
  exact ⟨i,hi⟩

/-- Minimum bucket search gives the same answer as minimum score search
on a successful isolation event. The accepted bucket is unique in V. -/
lemma lucky_key (hv : T.Valid) (s : Seed r) (j : Fin (r+1)) (h : s ∈ T.lucky j) :
    ∃ x, T.Isolated s j (T.key s j x).val x ∧
      (∀ y ∈ T.F, (T.key s j x).val ≤ (T.key s j y).val) ∧
      (T.key s j x).val * 2^j.val < T.low := by
  classical
  have hg : Good T.V (gridEligible T.F T.c T.rank T.low)
      (gridBucket T.c T.rank (2^j.val)) s := (Finset.mem_filter.mp h).2
  obtain ⟨x,hx,_,hmin,hunique,hlt⟩ :=
    grid_good_strict_min _ _ hv.subset _ hv.positive _ _ _ (by positivity) s hg
  refine ⟨x, ⟨hx,⟨hv.subset hx,rfl⟩,?_⟩,?_,hlt⟩
  · intro y hy
    exact by_contra fun hne => hunique y hy.1 hne hy.2
  intro y hy
  by_cases he : y = x
  · subst y; exact le_rfl
  have hxy := hmin y hy he
  have hc := hv.positive x (hv.subset hx)
  have hc' := hv.positive y (hv.subset hy)
  let k := (T.key s j x).val
  have hdiv : k * (2^j.val * T.c x) ≤ (T.rank (Hash.hash s x)).val :=
    Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^j.val*T.c y)).mpr
  apply Nat.le_of_mul_le_mul_right _ hc
  change k * (2^j.val * T.c y) * T.c x ≤ _
  nlinarith [Nat.mul_le_mul_right (T.c y) hdiv]

end PathPrinting.Forest.Direction
