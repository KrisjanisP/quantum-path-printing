module

public import PathPrinting.Spans

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality

variable {d n m : ℕ} {I J K : Span d} {f : Span d → ℝ} {x y C : ℝ}

def Layers (f : Span d → ℝ) (I : Span d) (n : ℕ) (x : ℝ) : Prop :=
  ∃ groups : Fin n → Finset (Span d),
    (∀ i, Separate (groups i) ∧ ∀ J ∈ groups i, I.left ≤ J.left ∧ J.right ≤ I.right) ∧
      x ≤ ∑ i, ∑ J ∈ groups i, f J

lemma Layers.zero (f : Span d → ℝ) (I : Span d) (n : ℕ) : Layers f I n 0 := by
  refine ⟨fun _ => ∅, ?_, ?_⟩
  · simp [Separate]
  · simp

lemma Layers.one (h : x ≤ f I) : Layers f I 1 x := by
  classical
  refine ⟨fun _ => {I}, ?_, ?_⟩
  · simp [Separate]
  · simpa using h

lemma Layers.stack (hx : Layers f I n x) (hy : Layers f I m y) :
    Layers f I (n+m) (x+y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨Fin.append a b, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using ha j
    · intro j
      simpa using hb j
  · rw [Fin.sum_univ_add]
    simpa using add_le_add hxa hyb

lemma Layers.siblings (hx : Layers f J n x) (hy : Layers f K n y)
    (hl : I.left = J.left) (hm : J.right = K.left) (hr : K.right = I.right) :
    Layers f I n (x+y) := by
  classical
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have dis (i : Fin n) : Disjoint (a i) (b i) := by
    apply Finset.disjoint_left.mpr
    intro L hL hL'
    have h₁ := (ha i).2 L hL
    have h₂ := (hb i).2 L hL'
    have := L.lt
    omega
  refine ⟨fun i => a i ∪ b i, ?_, ?_⟩
  · intro i
    constructor
    · intro L hL M hM hne
      rcases Finset.mem_union.mp hL with hL | hL <;>
        rcases Finset.mem_union.mp hM with hM | hM
      · exact (ha i).1 L hL M hM hne
      · left
        have h₁ := (ha i).2 L hL
        have h₂ := (hb i).2 M hM
        omega
      · right
        have h₁ := (hb i).2 L hL
        have h₂ := (ha i).2 M hM
        omega
      · exact (hb i).1 L hL M hM hne
    · intro L hL
      rcases Finset.mem_union.mp hL with hL | hL
      · have h := (ha i).2 L hL
        have := K.lt
        omega
      · have h := (hb i).2 L hL
        have := J.lt
        omega
  · calc
      x + y ≤ (∑ i, ∑ L ∈ a i, f L) + (∑ i, ∑ L ∈ b i, f L) :=
        add_le_add hxa hyb
      _ = ∑ i, ∑ L ∈ a i ∪ b i, f L := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_union (dis i)]

lemma Layers.cap (hx : Layers f I n x)
    (hc : ∀ s, Separate s → ∑ J ∈ s, f J ≤ C) : x ≤ n*C := by
  obtain ⟨a, ha, hxa⟩ := hx
  calc
    x ≤ ∑ i, ∑ J ∈ a i, f J := hxa
    _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum (fun i _ => hc (a i) (ha i).1)
    _ = n*C := by simp

end PathPrinting.Balls
