module

public import PathPrinting.FilterClock
public import PathPrinting.ComponentTest
public import PathPrinting.Label

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow

variable {V D E : Type} [Fintype V] [Fintype D] [Fintype E] {G F : SimpleGraph V}
  {K r : ℕ}

/-- The first summand supplies component calibration. Each row of the
second summand is a coupling of all threshold queries at one clock.
Execution only reads a single row and at most r+1 thresholds. -/
abbrev MemberIndex (K r : ℕ) := Index K ⊕ Fin (K+1) × Fin (2^r+1)

def below (label : V → Fin (2^r)) (T : Set V) (j : Fin (2^r+1)) : Set V :=
  {v | v ∈ T ∧ (label v).val < j.val}

def memberTable
    (L : Layout V Unit G.edgeSet D) (R : Layout V Unit F.edgeSet E)
    (H : ℝ) (label : V → Fin (2^r)) (T : Set V)
    (read : ∀ {D : Type} [Fintype D] {G : SimpleGraph V},
      Layout V Unit G.edgeSet D → ℝ → Set V → Index K → ℝ) : MemberIndex K r → ℝ
  | .inl i => read L H ∅ i
  | .inr (i,j) => read R H (below label T j) (i,true)

lemma member_range (L : Layout V Unit G.edgeSet D) (R : Layout V Unit F.edgeSet E)
    (H : ℝ) (label : V → Fin (2^r)) (T : Set V) (i : MemberIndex K r) :
    memberTable L R H label T ComponentTest.prob i ∈ Set.Icc (0:ℝ) 1 := by
  rcases i with i | ⟨i,j⟩ <;> exact ComponentTest.prob_range _ _ _ _

def tests (est : MemberIndex K r → ℝ) (i : Fin (K+1)) (j : ℕ) : Bool :=
  if hj : j ≤ 2^r then decide (1/8 < est (.inr (i,⟨j,Nat.lt_succ_of_le hj⟩))) else false

def memberAnswer (est : MemberIndex K r → ℝ) : Option (Fin (K+1) × Option ℕ) :=
  (first (fun a => est (.inl a)) (1/128)).map fun i => (i,memberLabel (tests est i) r)

theorem member_prefix (est : MemberIndex K r → ℝ) (i : Fin (K+1))
    (hi : first (fun a => est (.inl a)) (1/128) = some i) :
    ∃ s : Finset ℕ, s.card ≤ r+1 ∧ ∀ est' : MemberIndex K r → ℝ,
      (∀ j ≤ i, est' (.inl (j,false)) = est (.inl (j,false))) →
      (∀ j : Fin (2^r+1), j.val ∈ s → est' (.inr (i,j)) = est (.inr (i,j))) →
      memberAnswer est' = memberAnswer est := by
  obtain ⟨s,hs,hb,hl⟩ := member_local r (tests est i)
  refine ⟨s,hs,?_⟩
  intro est' ha he
  have hi' := first_local _ (fun a => est' (.inl a)) _ _ hi ha
  have ht := hl (tests est' i) (by
    intro j hj
    have h := hb _ hj
    simp [tests,h,he ⟨j,Nat.lt_succ_of_le h⟩ hj])
  simp only [memberAnswer, hi, hi', Option.map_some, ht]

def memberWork (r n i : ℕ) :=
  n * ((∑ j ∈ Finset.range (i+1), steps (tick j) 11) + (r+1)*steps (4*tick i) 11)

lemma member_work_le (r n i : ℕ) :
    memberWork r n i ≤ (r+1) * (n * (156 * tick i)) := by
  have h : memberWork r n i ≤ (r+1) * work 11 4 n i := by
    unfold memberWork work
    rw [mul_left_comm (r+1), mul_add (r+1)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _)
  exact h.trans (Nat.mul_le_mul_left _ (work_le 11 4 n i (by decide)))

def MemberSuccess (G F : SimpleGraph V) (x z : V) (c : V → ℝ) (H : ℝ)
    (label : V → Fin (2^r)) (T : Set V) (n : ℕ) (est : MemberIndex K r → ℝ) : Prop :=
  ∃ (i : Fin (K+1)) (out : Option ℕ), memberAnswer est = some (i,out) ∧
    OnePin.mass (cut G x c) ≤ (tick i : ℝ)^2 / H ∧
    (tick i : ℝ)^2 / H ≤ 1024 * OnePin.mass (cut G x c) ∧
    LabelResult label (fun v => v ∈ T ∧ F.Reachable z v) out ∧
    memberWork r n i ≤ (r+1) * (n * (156 * tick i))

theorem member_accurate (hG : G.IsAcyclic) (hFG : F ≤ G)
    (L : Layout V Unit G.edgeSet D) (R : Layout V Unit F.edgeSet E)
    (hz : G.Reachable (L.pin ()) (R.pin ())) (c : V → ℝ) (H : ℝ)
    (label : V → Fin (2^r)) (T : Set V) (K n : ℕ)
    (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v) (hm : 1 ≤ OnePin.mass (cut G (L.pin ()) c))
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G)
    (hv' : R.Valid c H) (hor' : GraphFlow.IsOrientation F R.G)
    (hd : DiameterAt G (L.pin ()) H)
    (hcap : 1024 * H * OnePin.mass (cut G (L.pin ()) c) ≤ (Calibration.clock K)^2)
    (est : MemberIndex K r → ℝ)
    (ha : ∀ j, |est j - memberTable L R H label T ComponentTest.ideal j| ≤ 1/512) :
    MemberSuccess G F (L.pin ()) (R.pin ()) c H label T n est := by
  obtain ⟨i,b,hi,hl,hu,_,_⟩ := ComponentTest.correct L c H ∅ n hH hc hm hv hor
    (hd _ Reachable.rfl) hcap (fun a => est (.inl a)) (fun a => ha (.inl a))
  have hf : first (fun a => est (.inl a)) (1/128) = some i := by
    unfold ComponentTest.answer at hi
    obtain ⟨j,hj,hij⟩ := Option.map_eq_some_iff.mp hi
    exact hj.trans (congrArg some (congrArg Prod.fst hij))
  have hvol : H * OnePin.mass (cut G (L.pin ()) c) ≤ (tick i:ℝ)^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < H)).mp hl
  refine ⟨i,memberLabel (tests est i) r,by rw [memberAnswer,hf]; rfl,hl,hu,
    member_correct r label _ _ ?_,member_work_le _ _ _⟩
  intro j hj
  let k : Fin (2^r+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have ht : |est (.inr (i,k)) - R.oneReading H (4*(tick i:ℝ)) (below label T k)| ≤ 1/512 := by
    simpa [memberTable,ComponentTest.ideal,ComponentTest.atClock] using ha (.inr (i,k))
  have hJ : (2:ℝ) ≤ tick i := by exact_mod_cast tick_ge i
  have hdec := filtered_target hG hFG R hz c H _ _ _ hH hJ hc hv' hor' hd hvol ht
  rw [tests,dite_eq_left hj,decide_eq_true_eq,← not_le,hdec,not_not]
  exact exists_congr fun v => by simp [below,k,and_assoc,and_comm]

/-- A single calibration in the old forest suffices to find the least
reachable target label in a further filtered component at a changed pin. -/
theorem member_failure (hG : G.IsAcyclic) (hFG : F ≤ G)
    (L : Layout V Unit G.edgeSet D) (R : Layout V Unit F.edgeSet E)
    (hz : G.Reachable (L.pin ()) (R.pin ())) (c : V → ℝ) (H : ℝ)
    (label : V → Fin (2^r)) (T : Set V) (K n : ℕ) (η : ℝ)
    (hH : 1 ≤ H) (hc : ∀ v, 0 ≤ c v) (hm : 1 ≤ OnePin.mass (cut G (L.pin ()) c))
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G)
    (hv' : R.Valid c H) (hor' : GraphFlow.IsOrientation F R.G)
    (hd : DiameterAt G (L.pin ()) H)
    (hcap : 1024 * H * OnePin.mass (cut G (L.pin ()) c) ≤ (Calibration.clock K)^2)
    (hn : 0 < n) (hη : 0 < η) (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(1/1024)^2) :
    (Confidence.batch (I := MemberIndex K r) (memberTable L R H label T ComponentTest.prob)
      (member_range L R H label T)).real
      {ω | ¬ MemberSuccess G F (L.pin ()) (R.pin ()) c H label T n (Confidence.estimate n ω)} ≤
      Fintype.card (MemberIndex K r) * η := by
  apply Confidence.batch_spec (I := MemberIndex K r)
    (memberTable L R H label T ComponentTest.prob) (memberTable L R H label T ComponentTest.ideal)
    (member_range L R H label T) (1/1024) (1/1024) η n hn (by norm_num) hη
    (by rintro (i | ⟨i,j⟩) <;> exact ComponentTest.bias _ _ _ _) hlog
  intro est hacc
  have ha (j : MemberIndex K r) :
      |est j - memberTable L R H label T ComponentTest.ideal j| ≤ 1/512 :=
    (hacc j).trans (by norm_num)
  exact member_accurate hG hFG L R hz c H label T K n hH hc hm hv hor hv' hor' hd hcap est ha

end PathPrinting.Forest
