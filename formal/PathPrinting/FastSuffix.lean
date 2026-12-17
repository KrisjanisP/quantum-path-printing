module

public import PathPrinting.PulseSteps

@[expose] public section
noncomputable section
namespace PathPrinting.Plan

variable {P : Pricing} {A : Type} {d m w : ℕ} {M : Plan P A d} {s t : Register d}

def Viable (M : Plan P A d) (s : Register d) (m : ℕ) :=
  ∃ k, M.Safe k s m ∧ M.Active k s

theorem Viable.spend (h : M.Viable s m) (he : M.step s = .spend w t) :
    w ≤ m ∧ 0 < w ∧ M.Viable t (m-w) := by
  obtain ⟨k, hs, ha⟩ := h
  cases k with
  | zero => simp [Safe] at hs
  | succ k =>
    simp only [Safe, he] at hs
    simp only [Active, he] at ha
    exact ⟨hs.1, ha.1, k, hs.2, ha.2⟩

theorem Viable.ask (h : M.Viable s m) {Y : Type} {p : PMF Y}
    {ok : P Y p w} {next : Y → Register d} (he : M.step s = .ask p w ok next) :
    w ≤ m ∧ 0 < w ∧ ∀ x ∈ p.support, M.Viable (next x) (m-w) := by
  obtain ⟨k, hs, ha⟩ := h
  cases k with
  | zero => simp [Safe] at hs
  | succ k =>
    simp only [Safe, he] at hs
    simp only [Active, he] at ha
    exact ⟨hs.1, ha.1, fun x hx => ⟨k, hs.2 x hx, ha.2 x hx⟩⟩

theorem Viable.stable (h : M.Viable s m) {j k : ℕ} (hj : m < j) (hk : m < k) :
    M.execute j s = M.execute k s := by
  induction j generalizing k s m with
  | zero => omega
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases hstep : M.step s with
      | halt a => simp only [execute, hstep]
      | spend w t =>
        obtain ⟨hw, hp, hv⟩ := h.spend hstep
        simp only [execute, hstep]
        apply Paid.seq_congr
        intro x i hx
        exact ih hv (by omega) (by omega)
      | ask p w ok next =>
        obtain ⟨hw, hp, hv⟩ := h.ask hstep
        simp only [execute, hstep]
        apply Paid.seq_congr
        intro x i hx
        obtain ⟨y, hy, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        have : y = x := (Prod.mk.inj he).1
        subst x
        exact ih (hv y hy) (by omega) (by omega)

end PathPrinting.Plan
