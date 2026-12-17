module

public import PathPrinting.FirstChance

@[expose] public section
noncomputable section
namespace PathPrinting.Confidence

def pairTry {A : Type} (p : PMF (Option A)) (q : A → PMF (Option A)) :
    PMF (Option (A × A)) :=
  p.bind fun
    | none => PMF.pure none
    | some x => (q x).map fun y => y.map (fun b => (x, b))

theorem pairTry_lower {A : Type} (p : PMF (Option A)) (q : A → PMF (Option A))
    (U W : Set A) (R : A → A → Prop) {a b : ℝ} (hb : 0 ≤ b)
    (hp : a ≤ chance p (some '' U))
    (hq : ∀ x ∈ U, b ≤ chance (q x) (some '' W))
    (h : ∀ x ∈ U, ∀ y ∈ W, R x y) :
    a * b ≤ chance (pairTry p q) (some '' {z | R z.1 z.2}) := by
  classical
  have hl := chance_bind_lower p
    (fun z => match z with
      | none => PMF.pure none
      | some x => (q x).map fun y => y.map (fun b => (x, b)))
    (some '' U) (some '' {z | R z.1 z.2}) hb (by
      rintro _ ⟨x, hx, rfl⟩
      apply (hq x hx).trans
      change chance (q x) (some '' W) ≤
        chance ((q x).map (fun y => y.map (fun b => (x, b)))) _
      rw [show chance ((q x).map (fun y => y.map (fun b => (x, b))))
          (some '' {z | R z.1 z.2}) =
          chance (q x) ((fun y => y.map (fun b => (x, b))) ⁻¹'
            (some '' {z | R z.1 z.2})) by
        simp only [chance, PMF.toOuterMeasure_map_apply]]
      apply chance_mono
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(x, y), h x hx y hy, rfl⟩)
  exact (mul_le_mul_of_nonneg_right hp hb).trans hl

theorem pairTry_miss {A : Type} (p : PMF (Option A)) (q : A → PMF (Option A))
    (U W : Set A) (R : A → A → Prop) {a b : ℝ} (hb : 0 ≤ b)
    (hp : miss p (fun z => z ∈ some '' U) ≤ a)
    (hq : ∀ x ∈ U, miss (q x) (fun z => z ∈ some '' W) ≤ b)
    (h : ∀ x ∈ U, ∀ y ∈ W, R x y) :
    miss (pairTry p q) (fun z => z ∈ some '' {t | R t.1 t.2}) ≤ a + b := by
  classical
  apply miss_bind hp hb
  rintro _ ⟨x, hx, rfl⟩
  change miss ((q x).map (fun y => y.map (fun b => (x, b)))) _ ≤ b
  have hm : miss ((q x).map (fun y => y.map (fun b => (x, b))))
      (fun z => z ∈ some '' {t | R t.1 t.2}) =
      miss (q x) (fun y => y.map (fun b => (x, b)) ∈ some '' {t | R t.1 t.2}) := by
    simp only [miss, PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq]
  rw [hm]
  exact (miss_mono (p := q x) (fun _ hy => by
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨(x, y), h x hx y hy, rfl⟩)).trans (hq x hx)

end PathPrinting.Confidence
