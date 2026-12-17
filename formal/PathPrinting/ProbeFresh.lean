module

public import PathPrinting.ScanBits
public import PathPrinting.ProbeRecipe
public import PathPrinting.DevicePlans
public import PathPrinting.RecipePricing

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Schedule Confidence MeasureTheory
open scoped Classical ENNReal

variable {V I : Type} [Fintype V] [Fintype I]

def probeMean (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J : ℕ) (i : I × Index J) : ℝ :=
  sample (H i.1) s t c (h i.1) J i.2

omit [Fintype I] in
theorem probeRange (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J : ℕ) (i : I × Index J) :
    probeMean H s t c h J i ∈ Set.Icc (0:ℝ) 1 :=
  (terminalLayout (H i.1) s t c (h i.1)).probeP_mem J 10 (h i.1) i.2

def probeDraw (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (i : (menu I J n).Index) :
    PMF ((menu I J n).Answer i) :=
  meanLaw (probeMean H s t c h J i) (probeRange H s t c h J i) n

omit [Fintype I] in
theorem probeAllowed (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (i : (menu I J n).Index) :
    WalkDraw V _ (probeDraw H s t c h J n i) ((menu I J n).price i) :=
  WalkDraw.probe (H i.1) s t c (h i.1) J n i.2

def probeDisplay (I : Type) (J n : ℕ) (d : I × Index J → Fin n → Bool) :
    Matrix I J := reports n (padSlots false d)

theorem probeFresh (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) :
    let m := ((law H s t c h J).map (takeSlots n)).toPMF
    ∀ i, Fresh (WalkDraw V) (menu I J n) m (probeDisplay I J n) i ∧
      Dialogue.marginal (menu I J n) m (probeDisplay I J n) i =
        probeDraw H s t c h J n i := by
  classical
  dsimp only
  intro i
  change I × Index J at i
  let _ : DecidableEq (I × Index J) := Classical.decEq _
  let m := ((law H s t c h J).map (takeSlots n)).toPMF
  let p := rowPMF (Confidence.trials (probeMean H s t c h J i) (probeRange H s t c h J i)) n
  let put := fun (x : Fin n → Bool) (d : I × Index J → Fin n → Bool) =>
    Function.update d i x
  have hl : p.bind (fun x => m.map (put x)) = m := by
    apply resample _ _ (fun d => d i)
    · intros; simp [put]
    · intros; simp [put]
    · intro x d
      let ν := fun j => Confidence.trials (probeMean H s t c h J j)
        (probeRange H s t c h J j)
      change rowPMF (ν i) n (d i) *
        ((Measure.infinitePi ν).map (takeSlots n)).toPMF (Function.update d i x) =
        rowPMF (ν i) n x * ((Measure.infinitePi ν).map (takeSlots n)).toPMF d
      rw [rows_prob ν, rows_prob ν]
      exact factor_swap (fun j => rowPMF (Confidence.trials (probeMean H s t c h J j)
        (probeRange H s t c h J j)) n) i d x
  have hr (j : I × Index J) (d : I × Index J → Fin n → Bool) :
      (menu I J n).read j (probeDisplay I J n d) = meanOf (d j) := rfl
  have hi (x : Fin n → Bool) d :
      (menu I J n).read i (probeDisplay I J n (put x d)) = meanOf x := by
    simp only [hr, put, Function.update_self]
    rfl
  constructor
  · refine ⟨_, p, put, meanOf, ?_, hl, hi, ?_⟩
    · exact probeAllowed H s t c h J n i
    · intro j hj x d
      change I × Index J at j
      change j ≠ i at hj
      rw [hr, hr]
      change meanOf (Function.update d i x j) = meanOf (d j)
      exact congrArg meanOf (Function.update_of_ne hj x d)
  · exact Dialogue.marginal_eq hl hi

theorem probe_fixed_for {P : Pricing} {A : Type} (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (f : Matrix I J → A × ℕ)
    (r : Dialogue (menu I J n) A) (extra : ∀ i, (menu I J n).Answer i → ℕ)
    (ho : r.Once (fun _ => True)) (he : ∀ e, (r.eval e,r.fee extra e) = f e)
    {u : ℕ} (hu : 20 ≤ u) (hs : ∀ F, Dialogue.FitsSize F r (2^(100*u)))
    (hp : ∀ i, P _ (probeDraw H s t c h J n i) ((menu I J n).price i)) :
    Forest.FixedCall V (probeCall H s t c h J n f) u P := by
  let d := probeDraw H s t c h J n
  let ok := probeAllowed H s t c h J n
  have hl : (r.paying d ok extra).law = probeCall H s t c h J n f := by
    have hh := ho.paying_law_of_eq (fun i => (probeFresh H s t c h J n i).1)
      extra d ok (fun i => (probeFresh H s t c h J n i).2)
    refine hh.trans ?_
    simp only [he]
    rfl
  rw [← hl]
  apply Recipe.lift_pricing (r.paying_permits d ok extra hp)
  intro m hm
  apply Recipe.localPlan_of rfl
  let F : ∀ i, Finset ((menu I J n).Answer i) :=
    fun _ => Finset.univ.image (@meanOf n)
  have hf (i : (menu I J n).Index) (x : (menu I J n).Answer i)
      (hx : x ∈ (d i).support) : x ∈ F i := by
    change x ∈ ((bitsLaw (probeMean H s t c h J i) (probeRange H s t c h J i) n).map meanOf).support at hx
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ((hs F).paying_stores d ok hf m extra).mono (timedSize_bits hu hm)

theorem probe_fixed {A : Type} (H : I → SimpleGraph V) (s t : V) (c : V → ℕ)
    (h : I → ℕ) (J n : ℕ) (f : Matrix I J → A × ℕ)
    (r : Dialogue (menu I J n) A) (extra : ∀ i, (menu I J n).Answer i → ℕ)
    (ho : r.Once (fun _ => True)) (he : ∀ e, (r.eval e,r.fee extra e) = f e)
    {u : ℕ} (hu : 20 ≤ u) (hs : ∀ F, Dialogue.FitsSize F r (2^(100*u))) :
    Forest.FixedCall V (probeCall H s t c h J n f) u :=
  probe_fixed_for H s t c h J n f r extra ho he hu hs (probeAllowed H s t c h J n)

end PathPrinting.Forest.Terminal
