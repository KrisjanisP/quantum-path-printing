module

public import PathPrinting.Intervals
public import PathPrinting.WitnessMap
public import PathPrinting.Cell
public import PathPrinting.Barrier

@[expose] public section
noncomputable section
namespace PathPrinting.Locality
open SimpleGraph PathEnergy GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- The only electrical hypothesis used to construct profiles. -/
def Resists (q : G.Walk x y) (γ : ℝ) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk q → 0 < w.length →
    ∃ r, IsResistance G a b r ∧ γ * w.length ≤ r

def gap (i j : ℕ) := (i-j)+(j-i)

variable {q : G.Walk x y} {γ : ℝ} {i j B d : ℕ}

lemma Resists.indexed (h : Resists q γ) (hi : i ≤ q.length) (hj : j ≤ q.length)
    (hne : i ≠ j) : ResistanceGE G (q.getVert i) (q.getVert j) (γ * (gap i j : ℝ)) := by
  have aux (a b : ℕ) (hab : a < b) (hb : b ≤ q.length) :
      ResistanceGE G (q.getVert a) (q.getVert b) (γ * ((b-a : ℕ) : ℝ)) := by
    obtain ⟨w, hw, hl⟩ := segment_exists q hab.le hb
    obtain ⟨r, hr, hle⟩ := h w hw (by omega)
    obtain ⟨u, hu, he⟩ := hr.2.1
    rw [hl] at hle
    exact ⟨u, hu, (mul_le_mul_of_nonneg_right hle (energy_nonneg _ _)).trans he⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [show gap i j = j-i by unfold gap; omega]
    exact aux i j hlt hj
  · rw [show gap i j = i-j by unfold gap; omega]
    exact resistance_symm.mpr (aux j i hgt hi)

omit [Fintype V] in
lemma index_path (hq : q.IsPath) (hi : i ≤ q.length) (hj : j ≤ q.length) :
    ∃ w : G.Walk (q.getVert i) (q.getVert j), w.IsPath ∧ w.length = gap i j := by
  rcases le_total i j with hij | hij
  · obtain ⟨w,hw,hl⟩ := segment_exists q hij hj
    exact ⟨w, Walk.isPath_of_isSubwalk hw hq, by unfold gap; omega⟩
  · obtain ⟨w,hw,hl⟩ := segment_exists q hij hi
    exact ⟨w.reverse, (Walk.isPath_of_isSubwalk hw hq).reverse, by
      rw [Walk.length_reverse]; unfold gap; omega⟩

/-- One representative suffices for any nonempty cell of diameter at
most d separated from the center by at least B*d. -/
lemma far_cell (hq : q.IsPath) (h : Resists q γ) (hi : i ≤ q.length)
    (hγ : 0 < γ) (hB : 0 < B) (hscale : 4 ≤ γ*B) (hd : 0 < d) (P : ℕ → Prop)
    (hfar : ∀ j, P j → j ≤ q.length ∧ B*d ≤ gap i j)
    (hdiam : ∀ a b, P a → P b → gap a b ≤ d) :
    Barrier G (q.getVert i) q.getVert P (4/(γ*B*d)) := by
  by_cases hp : ∃ k, P k
  · obtain ⟨k,hk⟩ := hp
    obtain ⟨hk',hsep⟩ := hfar _ hk
    have hne : i ≠ k := by
      have hgap := (Nat.mul_pos hB hd).trans_le hsep
      rintro rfl
      simp [gap] at hgap
    have hs : γ * B * d ≤ γ * (gap i k : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsep) hγ.le
    obtain ⟨f,hf,hx,he,hz⟩ := cell_voltage (by exact_mod_cast hd : (0:ℝ) < d)
      ((mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg d)).trans hs)
      (h.indexed hi hk' hne)
    refine ⟨f,hf,hx,he.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs),?_⟩
    intro j hj
    obtain ⟨w,hw,hl⟩ := index_path hq hk' (hfar _ hj).1
    exact hz w hw (by exact_mod_cast hl.trans_le (hdiam k j hk hj))
  · exact Barrier.empty (fun j hj => hp ⟨j,hj⟩) (by positivity)

lemma shell (hq : q.IsPath) (h : Resists q γ) (hi : i ≤ q.length)
    (hγ : 0 < γ) (hB : 0 < B) (hscale : 4 ≤ γ*B) (hd : 0 < d) :
    Barrier G (q.getVert i) q.getVert
      (fun j => j ≤ q.length ∧ B*d ≤ gap i j ∧ gap i j < B*(2*d)) (8/(γ*d)) := by
  have cell (t : ℕ) (ht : B ≤ t) :
      Barrier G (q.getVert i) q.getVert
        (fun j => j ≤ q.length ∧ t*d ≤ gap i j ∧ gap i j < (t+1)*d)
        (4/(γ*B*d) + 4/(γ*B*d)) := by
    let P (j : ℕ) := j ≤ q.length ∧ t*d ≤ gap i j ∧ gap i j < (t+1)*d
    have hfar (j : ℕ) (hj : P j) : j ≤ q.length ∧ B*d ≤ gap i j :=
      ⟨hj.1,(Nat.mul_le_mul_right d ht).trans hj.2.1⟩
    have hleft := far_cell hq h hi hγ hB hscale hd (fun j => P j ∧ j ≤ i)
      (fun j hj => hfar j hj.1) (by
        intro a b ha hb
        simp only [P, gap, Nat.add_mul, one_mul] at ha hb
        unfold gap
        omega)
    have hright := far_cell hq h hi hγ hB hscale hd (fun j => P j ∧ i ≤ j)
      (fun j hj => hfar j hj.1) (by
        intro a b ha hb
        simp only [P, gap, Nat.add_mul, one_mul] at ha hb
        unfold gap
        omega)
    exact (hleft.union hright).mono (fun j hj =>
      (le_total j i).imp (fun hji => ⟨hj,hji⟩) (fun hij => ⟨hj,hij⟩)) le_rfl
  apply (Barrier.band (gap i) B d B q.length cell).mono
  · intro j hj
    rwa [show (B+B)*d = B*(2*d) by ring]
  · have hb : (0:ℝ) < B := by exact_mod_cast hB
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    exact le_of_eq (by field_simp; ring)

/-- Cover all far indices, doubling the cell size at each stage. The
energy budget includes the geometric tail, even for an incomplete shell. -/
theorem path_barrier (hq : q.IsPath) (h : Resists q γ) (hi : i ≤ q.length)
    (hγ : 0 < γ) (hB : 0 < B) (hscale : 4 ≤ γ*B) (hd : 0 < d) :
    Barrier G (q.getVert i) q.getVert
      (fun j => j ≤ q.length ∧ B*d ≤ gap i j) (16/(γ*d)) := by
  suffices aux : ∀ n d : ℕ, 0 < d → q.length < B*d + n →
      Barrier G (q.getVert i) q.getVert
        (fun j => j ≤ q.length ∧ B*d ≤ gap i j) (16/(γ*d)) from
    aux (q.length+1) d hd (by omega)
  intro n
  induction n with
  | zero =>
    intro d hd hn
    apply Barrier.empty _ (by positivity)
    intro j hj
    unfold gap at hj
    omega
  | succ n ih =>
    intro d hd hn
    have hbd := Nat.mul_pos hB hd
    have hnext : q.length < B*(2*d)+n := by
      rw [show B*(2*d) = B*d + B*d by ring]
      omega
    apply ((shell hq h hi hγ hB hscale hd).union
      (ih (2*d) (by omega) hnext)).mono
    · rintro j ⟨hj,hj'⟩
      rcases lt_or_ge (gap i j) (B*(2*d)) with hlt | hge
      · exact Or.inl ⟨hj,hj',hlt⟩
      · exact Or.inr ⟨hj,hge⟩
    · push_cast
      exact le_of_eq (by ring)

end PathPrinting.Locality
