module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

theorem limited_prefix {V S : Type} (step : Scribe V S) (k : ℕ) (x : S) (M : ℕ)
    (w : (Option Bool × List V) × ℕ) (hw : w ∈ (step.limited k x M).support) :
    ∃ z ∈ (step.run k x).support, w.1.2 <+: z.1.2 ∧
      (if z.2 ≤ M then w = ((some z.1.1,z.1.2),z.2)
       else w.1.1 = none ∧ w.2 = M) := by
  induction k generalizing M x w with
  | zero =>
    have hw' : w = ((some false,[]),0) := by simpa [limited, Paid.ret] using hw
    subst w
    exact ⟨((false,[]),0), by simp [run, Paid.ret], by simp⟩
  | succ k ih =>
    rw [limited] at hw
    obtain ⟨t, ht, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨⟨a,i⟩, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    by_cases hi : i ≤ M
    · simp only [hi, ↓reduceIte] at hw
      rcases a with b | ⟨v,y⟩
      · have he : w = ((some b,[]),i) := by simpa using hw
        subst w
        refine ⟨((b,[]),i), ?_, by simp [hi]⟩
        rw [run, Paid.seq]
        apply (PMF.mem_support_bind_iff _ _ _).2
        refine ⟨(Sum.inl b,i), ha, ?_⟩
        simp [Paid.ret]
      · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        obtain ⟨z, hz, hp, hc⟩ := ih y (M-i) u hu
        refine ⟨(append v z.1,i+z.2), ?_, ?_⟩
        · rw [run, Paid.seq]
          apply (PMF.mem_support_bind_iff _ _ _).2
          refine ⟨(Sum.inr (v,y),i), ha, ?_⟩
          apply (PMF.mem_support_map_iff _ _ _).2
          refine ⟨(append v z.1,z.2), ?_, ?_⟩
          · apply (PMF.mem_support_map_iff _ _ _).2
            exact ⟨z,hz,rfl⟩
          · rfl
        · constructor
          · rcases hp with ⟨l, hl⟩
            exact ⟨l, by simp only [keep, append]; rw [List.append_assoc, hl]⟩
          · by_cases hzM : z.2 ≤ M-i
            · have hsum : i+z.2 ≤ M := by omega
              simp only [hzM, ↓reduceIte] at hc
              simp only [hsum, ↓reduceIte]
              subst u
              rfl
            · have hsum : ¬ i+z.2 ≤ M := by omega
              simp only [hzM, ↓reduceIte] at hc
              simp only [hsum, ↓reduceIte]
              simp only [keep]
              exact ⟨hc.1, by omega⟩
    · simp only [hi, ↓reduceIte] at hw
      have he : w = ((none,[]),M) := by simpa using hw
      subst w
      rcases a with b | ⟨v,y⟩
      · refine ⟨((b,[]),i), ?_, ?_⟩
        · rw [run, Paid.seq]
          apply (PMF.mem_support_bind_iff _ _ _).2
          refine ⟨(Sum.inl b,i), ha, ?_⟩
          simp [Paid.ret]
        · simp [hi]
      · obtain ⟨z,hz⟩ := (step.run k y).support_nonempty
        refine ⟨(append v z.1,i+z.2), ?_, ?_⟩
        · rw [run, Paid.seq]
          apply (PMF.mem_support_bind_iff _ _ _).2
          refine ⟨(Sum.inr (v,y),i), ha, ?_⟩
          apply (PMF.mem_support_map_iff _ _ _).2
          refine ⟨(append v z.1,z.2), ?_, rfl⟩
          apply (PMF.mem_support_map_iff _ _ _).2
          exact ⟨z,hz,rfl⟩
        · have hs : ¬ i+z.2 ≤ M := by omega
          simp [hs]

end PathPrinting.Scribe
