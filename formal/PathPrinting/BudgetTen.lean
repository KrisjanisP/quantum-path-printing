module

public import PathPrinting.BudgetShift
public import PathPrinting.BudgetLocal

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Locality SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V} {d n : ℕ}
  {p o : G.Walk s t} {c : V → ℝ} {β γ U η a N : ℝ}
  {S : Finset (Span o.length)} {X : Fin 10 → ℝ} {Y : Span o.length → Fin 10 → ℝ}

/-- Explicit sufficient large-size conditions. The last two only
involve the fixed parameters and the dyadic size parameter N. -/
structure Room (n : ℕ) (N a U γ η : ℝ) : Prop where
  size : 1 ≤ N
  log : (Nat.log 2 n:ℝ)+1 ≤ N
  base : 0 < a
  small : a ≤ 1/100
  reach : 1 ≤ U
  gamma : 0 < γ
  rate : 0 < η
  energy : 256*U*N^10 ≤ η*N^32
  mass : 25600*U*(2602*U/((a/16)*γ^2)) ≤ η*N^3

theorem Room.precision (h : Room n N a U γ η) (i : Fin 10) :
    0 < theta N a i ∧ theta N a i ≤ 1/100 := by
  have hn := zero_lt_one.trans_le h.size
  have ha := h.base
  exact ⟨by unfold theta; positivity,
    (div_le_self ha.le (one_le_pow₀ h.size)).trans h.small⟩

theorem Room.profiles (h : Room (Fintype.card V) N a U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (i : Fin 10) :
    ∃ f, Profiles o U (theta N a i / 16) γ f := by
  obtain ⟨ht,ht'⟩ := h.precision i
  exact optimum_profiles p hP hb hp h.gamma hg o ho h.reach (by positivity) (by linarith)

theorem potential_sum {ι : Type} (s : Finset ι) (N : ℝ) (Y : ι → Fin 10 → ℝ) :
    ∑ j ∈ s, potential N (Y j) = potential N (fun i => ∑ j ∈ s, Y j i) := by
  unfold potential
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The profile estimate is applied to an arbitrary original optimum.
The parent need only cover the selected pins. -/
theorem contract (h : Room (Fintype.card V) N a U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (hc : ∀ v, 0 ≤ c v)
    (hs : Separate S) (hd : 0 < d)
    (hx : Readings G c x y d U N a X)
    (hy : ∀ I ∈ S, Readings G c (o.getVert I.left) (o.getVert I.right) I.len U N a (Y I))
    (hpin : ∀ I ∈ S, ClockReuse.Ball G x (o.getVert I.left) d ∧
      ClockReuse.Ball G x (o.getVert I.right) d)
    (hl : η*N^32*(∑ I ∈ S, (I.len:ℝ)) ≤ d) :
    N^14 * (∑ I ∈ S, potential N (Y I)) ≤ potential N X := by
  have hu := zero_lt_one.trans_le h.reach
  have hn := zero_lt_one.trans_le h.size
  have hr := h.rate
  rw [potential_sum]
  apply weighted_sum h.size (fun i => (hx i).positive.le)
  intro i
  obtain ⟨f,hf⟩ := h.profiles hP hb hp hg ho i
  have ht := (h.precision i).1
  have he : 256*U*theta N a (up i) ≤ η*N^32*theta N a i := calc
    _ ≤ 256*U*(N^10*theta N a i) :=
      mul_le_mul_of_nonneg_left (theta_up h.size h.base.le i) (by positivity)
    _ = 256*U*N^10*theta N a i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.energy ht.le
  have hrow : OnSpans o c U (theta N a i) S (fun I => Y I i) := fun I hI => hy I hI i
  have hstep := hrow.localized h.reach hc ht hf hs (hx (up i)) hd
    (by positivity : 0 < η*N^32) hpin he hl
  apply shift h.size hr (hx (up i)).positive.le i h.mass
  exact hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (overlap_bound h.size hu h.base h.gamma h.log i) (by positivity)) (sq_nonneg _))

/-- Global comparison, before simplifying the explicit coefficient
into powers of the size parameter. -/
theorem total (h : Room (Fintype.card V) N a U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (hc : ∀ v, 0 ≤ c v)
    (hs : Separate S)
    (hy : ∀ I ∈ S, Readings G c (o.getVert I.left) (o.getVert I.right) I.len U N a (Y I)) :
    (∑ I ∈ S, potential N (Y I)) ≤
      potential N (fun i => Real.sqrt (16*U*overlap (Fintype.card V) U (theta N a i/16) γ)) *
        Real.sqrt (o.length*OnePin.mass (Slots.cut G s c)) := by
  rw [potential_sum,potential,potential,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨f,hf⟩ := h.profiles hP hb hp hg ho i
  have hrow : OnSpans o c U (theta N a i) S (fun I => Y I i) := fun I hI => hy I hI i
  have hstep := hrow.global h.reach hc (h.precision i).1 hf hs
  have ht := (h.precision i).1
  have hu := zero_lt_one.trans_le h.reach
  have hn := zero_lt_one.trans_le h.size
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hn.le _)
  rw [← Real.sqrt_mul (by unfold overlap; positivity)]
  apply Real.le_sqrt_of_sq_le
  exact hstep.trans_eq (by ring)

end PathPrinting.Electrical.Ten
