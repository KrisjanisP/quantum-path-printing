module

public import PathPrinting.Shears
public import PathPrinting.BitFields
public import PathPrinting.Spaced
public import PathPrinting.HashHits

@[expose] public section

namespace PathPrinting.SeedWalk

open Hash

/-- The two little-endian coordinates, sliced into diagonals,
translation and the remaining unused high bits. -/
def pack {u r : ℕ} (hr : 0 < r) (h : 3*r-1 ≤ 2*u) :
    Torus u ≃ Seed r × Bits (2*u-(3*r-1)) :=
  ((torusWord u).trans (fields (3*r-1) (2*u-(3*r-1)) (by omega))).trans
    ((fields (2*r-1) r (by omega)).prodCongr (Equiv.refl _))

theorem pack_diagonal {u r : ℕ} (hr : 0 < r) (h : 3*r-1 ≤ 2*u)
    (x : Torus u) (i : Fin (2*r-1)) :
    (pack hr h x).1.1 i = torusWord u x ⟨i.val,by omega⟩ := rfl

theorem pack_translation {u r : ℕ} (hr : 0 < r) (h : 3*r-1 ≤ 2*u)
    (x : Torus u) (i : Fin r) :
    (pack hr h x).1.2 i = torusWord u x ⟨2*r-1+i.val,by omega⟩ := rfl

theorem pack_padding {u r : ℕ} (hr : 0 < r) (h : 3*r-1 ≤ 2*u)
    (x : Torus u) (i : Fin (2*u-(3*r-1))) :
    (pack hr h x).2 i = torusWord u x ⟨3*r-1+i.val,by omega⟩ := rfl

noncomputable def pull {A B : Type} [Fintype A] (f : A → B) (s : Finset B) :
    Finset A := by
  classical
  exact Finset.univ.filter fun x => f x ∈ s

@[simp] theorem mem_pull {A B : Type} [Fintype A] (f : A → B)
    (s : Finset B) (x : A) : x ∈ pull f s ↔ f x ∈ s := by
  classical
  simp [pull]

theorem density_pull {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty C] (e : A ≃ B × C) (s : Finset B) :
    density (pull (fun a => (e a).1) s) = density s := by
  classical
  have hc : (pull (fun a => (e a).1) s).card =
      s.card * Fintype.card C := by
    have he := Fintype.card_congr (Equiv.subtypeEquiv e
      (p := fun a => a ∈ pull (fun a => (e a).1) s)
      (q := fun p => p ∈ s ×ˢ (Finset.univ : Finset C))
      (by intro a; simp))
    change Fintype.card ↥(pull (fun a => (e a).1) s) =
      Fintype.card ↥(s ×ˢ (Finset.univ : Finset C)) at he
    simpa only [Fintype.card_coe, Finset.card_product, Finset.card_univ] using he
  have ha : Fintype.card A = Fintype.card B * Fintype.card C := by
    simpa using Fintype.card_congr e
  have hn : (Fintype.card C : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold density
  rw [hc, ha]
  push_cast
  exact mul_div_mul_right _ _ hn

end PathPrinting.SeedWalk
