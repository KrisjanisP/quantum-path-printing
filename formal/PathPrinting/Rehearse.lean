module

public import PathPrinting.Early
public import PathPrinting.Viable

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

def attempts (n a : ℕ) := (a+3)*Nat.clog 2 n

def retryFailure {A : Type} [Fintype A] (S B : Set A) (k : ℕ) :=
  chance {draw : Fin k → A | ¬ Reliable S B draw}

lemma retry_margin (n a : ℕ) (hn : 2 ≤ n) :
    1/(2:ℝ)^(attempts n a) + 2*(2/(n:ℝ)^(a+3)) ≤ 1/(n:ℝ)^a := by
  have h : (n:ℝ)^(a+3) ≤ 2^attempts n a := by
    rw [attempts,Nat.mul_comm,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) (a+3)
  have h3 : 5 ≤ (n:ℝ)^3 := by
    exact_mod_cast le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left hn 3)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ 1/(n:ℝ)^(a+3) + 2*(2/(n:ℝ)^(a+3)) :=
      add_le_add_left (one_div_le_one_div_of_le (by positivity) h) _
    _ = 5/(n:ℝ)^(a+3) := by ring
    _ ≤ _ := by
      rw [pow_add]
      field_simp
      exact h3

/-- The first seed passing both exact tests exists and all surviving
trials up to it, even those rejected by the counter, are safe and tagged.
For confidence exponent a, the single-word bounds use exponent a+3. -/
theorem rehearse_for (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T (a+3)
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n (a+3)
    ∀ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
      (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
      let S := {ω : Ω | Q.Accepts (seeds e ω.1) T}
      let B := {ω : Ω | Q.Unsafe (seeds e ω.1) f c (seeds g ω.2)}
      retryFailure S B (attempts n a) ≤ 1/(n:ℝ)^a := by
  intro n Q u w r Ω e g
  obtain ⟨_,hs,hb⟩ := viable_for hG p hp T (a+3) hT hl hu (by omega) c hc hw f e g
  intro S B
  have hn' : 2 ≤ n := by
    have h := baseLog_spec n (by unfold n; omega)
    unfold n at *
    omega
  have hs' : 7/8 ≤ chance S := hs
  exact (reliable_le S B (by linarith) (attempts n a)).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) _).trans
      (retry_margin n a hn'))


theorem rehearse (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hT : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (hn : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T (a+3)
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n (a+3)
    ∃ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
      (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
      let S := {ω : Ω | Q.Accepts (seeds e ω.1) T}
      let B := {ω : Ω | Q.Unsafe (seeds e ω.1) f c (seeds g ω.2)}
      retryFailure S B (attempts n a) ≤ 1/(n:ℝ)^a := by
  intro n Q u w r Ω
  obtain ⟨e,g,_⟩ := viable_tapes hG p hp T (a+3) hT hl hu (by omega) c hc hw f
  exact ⟨e,g,rehearse_for hG p hp T a hT hl hu hn c hc hw f e g⟩

end PathPrinting.Forest
