module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type} {step : Scribe V S} {rank : S → ℕ} {a : ℕ}

def Ranked (step : Scribe V S) (rank : S → ℕ) (a : ℕ) :=
  ∀ x v y i, (.inr (v,y),i) ∈ (step x).support → rank y + 1 ≤ rank x + a*i

private theorem timed_step {x : S} {m i : ℕ} {v : Option V} {y : S}
    (hz : (some (.inr (v,y)),i) ∈ ((step x).timeout m).support) :
    (.inr (v,y),i) ∈ (step x).support ∧ i ≤ m := by
  obtain ⟨⟨b,j⟩, hb, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  split at he
  next hj =>
    cases he
    exact ⟨hb,hj⟩
  next => simp at he

theorem Ranked.stable (h : Ranked step rank a) {k l : ℕ} (x : S) (m : ℕ)
    (hk : rank x + a*m < k) (hl : rank x + a*m < l) :
    step.limited k x m = step.limited l x m := by
  induction k generalizing x m l with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [limited, limited]
      ext w
      simp only [PMF.bind_apply]
      apply tsum_congr
      rintro ⟨b,i⟩
      by_cases hz : (step x).timeout m (b,i) = 0
      · simp [hz]
      · rcases b with _ | (b | ⟨v,y⟩)
        · rfl
        · rfl
        · have hs := timed_step (step := step) (show (some (.inr (v,y)),i) ∈
              ((step x).timeout m).support from hz)
          have hr := h x v y i hs.1
          have hm : a*m = a*i + a*(m-i) := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hs.2]
          have hk' : rank y + a*(m-i) < k := by omega
          have hl' : rank y + a*(m-i) < l := by omega
          dsimp only
          rw [ih y (m-i) hk' hl']

theorem Ranked.length (h : Ranked step rank a) (k : ℕ) (x : S) (m : ℕ) :
    ∀ z ∈ (step.limited k x m).support, z.1.2.length ≤ rank x + a*z.2 := by
  induction k generalizing x m with
  | zero =>
    intro z hz
    have he : z = ((some false,[]),0) := by simpa [limited,Paid.ret] using hz
    rw [he]
    simp
  | succ k ih =>
    intro z hz
    rw [limited] at hz
    obtain ⟨⟨b,i⟩, hb, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rcases b with _ | (b | ⟨v,y⟩)
    · have he : z = ((none,[]),m) := by simpa using hz
      rw [he]; simp
    · have he : z = ((some b,[]),i) := by simpa using hz
      rw [he]; simp
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hr := h x v y i (timed_step (step := step) hb).1
      have hw' := ih y (m-i) w hw
      cases v <;> simp [keep, Nat.mul_add] at * <;> omega

end PathPrinting.Scribe
