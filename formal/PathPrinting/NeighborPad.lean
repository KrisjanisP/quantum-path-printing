module

public import PathPrinting.NeighborPrint

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid Forest

variable {V : Type} {G : SimpleGraph V} {c : V → ℕ} {B : Bank V c} {b A : ℕ} {α : ℝ}

/-- Add an empty half without changing the address of any neighbor. -/
def doubleBank (B : Bank V c) : Bank V (padded c) :=
  fun v i => if h : i.val < c v then B v ⟨i.val,h⟩ else none

theorem CoversGraph.double (h : CoversGraph B G) : CoversGraph (doubleBank B) G := by
  intro v u
  rw [h v u]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨⟨i.val,by unfold padded; omega⟩,?_⟩
    simpa [doubleBank,i.isLt] using hi
  · rintro ⟨i,hi⟩
    unfold doubleBank at hi
    split at hi
    · exact ⟨_,hi⟩
    · contradiction

theorem CoversGraph.capacity [Fintype V] (h : CoversGraph B G) (v : V) :
    ports G v ≤ c v := by
  classical
  let d := fun i => (B v i).getD v
  have hs : G.neighborFinset v ⊆ Finset.univ.image d := by
    intro u hu
    obtain ⟨i,hi⟩ := (h v u).mp ((G.mem_neighborFinset v u).mp hu)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [d,hi]⟩
  rw [ports_eq_degree,← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

def Settings.slotRate (P : Settings) (b A : ℕ) (α : ℝ) (N : ℕ) (δ : ℝ) :=
  P.multiplier (P.repetitions b A α N δ) b A α * P.coefficient b α N

theorem Settings.Ready.slotRate_nonneg {P : Settings} (h : P.Ready b A α) (N : ℕ) (δ : ℝ) :
    0 ≤ P.slotRate b A α N δ :=
  mul_nonneg (P.mult_nonneg _ _ _ _) (h.coefficient_nonneg _)

def Settings.bankLaw [Fintype V] [LinearOrder V] (P : Settings)
    (B : Bank V c) (G : SimpleGraph V) (b A : ℕ) (α : ℝ) (s t : V) (K : ℕ) (M δ : ℝ) :=
  P.slotLaw (doubleBank B) (P.repetitions b A α (Fintype.card V) δ) G b A α s t K (2*M)

/-- The supplied bank may have holes or repeated neighbors. A single
positive capacity per vertex is enough before padding. -/
theorem ball_bank (V : Type) [Fintype V] [LinearOrder V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (M δ : ℝ) (hd : 0 < δ) :
    let N := Fintype.card V
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      P.heightCap N ≤ maxDepth A α N ∧
      P.Planned b α N (2*M) (nodeBudget A α N (δ/2)) ∧
      ∀ (G : SimpleGraph V) (s t : V) (c : V → ℕ) (B : Bank V c) (K : ℕ),
        let C := P.slotRate b A α N δ
        let law := P.bankLaw B G b A α s t K M δ
        Bound law ⌈C * Real.sqrt ((K:ℝ)*(2*M))⌉₊ ∧
        (CoversGraph B G → (∀ v, 1 ≤ c v) → OnePin.mass (cut G s (weight c)) ≤ M →
          G.dist s t ≤ K → (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t)
            (C * Real.sqrt ((G.dist s t:ℝ)*(2*OnePin.mass (cut G s (weight c))))) δ) := by
  intro N
  obtain ⟨P,h,hγ,hm,hplan,hall⟩ := ball_slots V hb hA ha ha' (2*M) δ hd
  refine ⟨P,h,hγ,hm,hplan,?_⟩
  intro G s t c B K C law
  obtain ⟨hcap,hok⟩ := hall G s t (padded c) (doubleBank B) K
  rw [padded_mass] at hok
  exact ⟨hcap,fun hB hc hmass => hok hB.double (padded_capacity hc hB.capacity)
    (mul_le_mul_of_nonneg_left hmass (by norm_num))⟩

end PathPrinting.Balls
