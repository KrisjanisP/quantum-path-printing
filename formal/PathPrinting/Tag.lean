module

public import PathPrinting.TagSearch
public import PathPrinting.TagTail
public import PathPrinting.Chance

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Direction

open Hash SeedWalk MeasureTheory ProbabilityTheory
variable {A : Type} [Fintype A] {u r z : ℕ}

/-- A fixed family, potentially obtained after seeing a different tape.
The estimated volumes, widths, chosen checkpoints and compatible label
answers may depend on the entire direction tape. -/
theorem tag_family (T : A → Direction r) (hv : ∀ a, (T a).Valid)
    (e : Torus u ≃ Seed r × Bits z) (b : ℕ) :
    chance {w : Coins u 1 (trials b) | ∃ a, ¬ (T a).Works (seeds e w)} ≤
      (Fintype.card A:ℝ) * (r+1) / (2:ℝ)^b := by
  classical
  let W := Coins u 1 (trials b)
  let _ : MeasurableSpace W := ⊤
  have : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  let μ := uniformOn (Set.univ : Set W)
  let E (p : A × Fin (r+1)) : Set W :=
    {w | ∀ i, seeds e w i ∈ (T p.1).bad p.2}
  have hsub : {w : W | ∃ a, ¬ (T a).Works (seeds e w)} ⊆ ⋃ p, E p := by
    rintro w ⟨a,ha⟩
    have hn : ¬ (T a).Covered (seeds e w) := fun h => ha ((T a).works (hv a) _ h)
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact Set.mem_iUnion.mpr ⟨(a,j),fun i => by_contra fun h => hj ⟨i,h⟩⟩
  calc
    _ ≤ μ.real (⋃ p, E p) := measureReal_mono hsub
    _ ≤ ∑ p, μ.real (E p) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _p : A × Fin (r+1), 1/(2:ℝ)^b := Finset.sum_le_sum fun p _ =>
      miss_all e b _ ((T p.1).bad_density (hv _) _)
    _ = _ := by simp [Fintype.card_prod,div_eq_mul_inv]

def width (n : ℕ) := 10 * Nat.clog 2 n
def side (n : ℕ) := 15 * Nat.clog 2 n
def confidence (n a : ℕ) := (a+8)*Nat.clog 2 n

lemma room_of_mass (n : ℕ) (hn : 17 ≤ Nat.clog 2 n) (m : ℕ) (hm : m ≤ 2*n^2) :
    65536*m ≤ 2^width n := by
  have hh := Nat.le_pow_clog (by decide : 1 < 2) n
  calc
    _ ≤ 65536 * (2*(2^Nat.clog 2 n)^2) := Nat.mul_le_mul_left _
      (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)))
    _ = 2^(17 + Nat.clog 2 n * 2) := by rw [pow_add,pow_mul]; ring
    _ ≤ 2^width n := Nat.pow_le_pow_right (by decide) (by unfold width; omega)

lemma enough (n a : ℕ) (hn : 17 ≤ Nat.clog 2 n) (hA : Fintype.card A ≤ n^6) :
    (Fintype.card A:ℝ) * (width n + 1) / (2:ℝ)^confidence n a ≤ 1/(n:ℝ)^a := by
  let ℓ := Nat.clog 2 n
  have hℓ : 17 ≤ ℓ := hn
  have hp : (0:ℝ) < n := by
    exact_mod_cast lt_trans (by positivity : 0 < 2^(ℓ-1))
      (Nat.pow_lt_of_lt_clog (by unfold ℓ; omega))
  have hh : ℓ ≤ 2^ℓ := Nat.lt_two_pow_self.le
  have hl : 11 ≤ 2^ℓ := by omega
  have hw : width n + 1 ≤ (2^ℓ)^2 := by
    change 10*ℓ + 1 ≤ _
    nlinarith
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hmul : Fintype.card A * (width n + 1) * n^a ≤ 2^confidence n a := calc
    _ ≤ (2^ℓ)^6 * (2^ℓ)^2 * (2^ℓ)^a := Nat.mul_le_mul
      (Nat.mul_le_mul (hA.trans (Nat.pow_le_pow_left h 6)) hw) (Nat.pow_le_pow_left h _)
    _ = 2^confidence n a := by
      rw [← pow_add,← pow_add,← pow_mul]
      congr 1
      unfold confidence ℓ
      ring
  exact_mod_cast hmul

lemma tape_size (n a : ℕ) (hn : 17 ≤ Nat.clog 2 n) :
    ∃ b ≤ (34 + 16000000*(a+8)) * Nat.clog 2 n,
      Fintype.card (Coins (side n) 1 (trials (confidence n a))) = 2^b := by
  refine ⟨_,?_,word_card _ _ _⟩
  unfold trials side confidence
  nlinarith

/-- Simultaneous direction codes with a logarithmic fresh tape.
Uses at most n^6 predetermined contexts, each with a separate forward set. -/
theorem tags (n a : ℕ) (hn : 17 ≤ Nat.clog 2 n) (hA : Fintype.card A ≤ n^6)
    (T : A → Direction (width n)) (hv : ∀ x, (T x).Valid) :
    let L := trials (confidence n a)
    (∃ b ≤ (34 + 16000000*(a+8)) * Nat.clog 2 n,
      Fintype.card (Coins (side n) 1 L) = 2^b) ∧
    ∃ e : Torus (side n) ≃ Seed (width n) × Bits (2*side n-(3*width n-1)),
      chance {w : Coins (side n) 1 L | ∃ x, ¬ (T x).Works (seeds e w)} ≤ 1/(n:ℝ)^a := by
  have hr : 0 < width n := by unfold width; omega
  have hpad : 3*width n-1 ≤ 2*side n := by unfold width side; omega
  let e := pack hr hpad
  exact ⟨tape_size n a hn,e,(tag_family T hv e _).trans (enough n a hn hA)⟩

end PathPrinting.Forest.Direction
