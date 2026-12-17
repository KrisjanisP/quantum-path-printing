module

public import PathPrinting.ArborLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)
  (f : ∀ i : Op b c (a+2), PMF (Output i))

private theorem logServe_zero {A : Type} (t : Micro b c (a+2) A) (z)
    (hz : z ∈ (Dialogue.logServe (q := panel b c (a+2)) f (fun _ => (0:ℕ)) t).support) :
    z.1.2 = 0 := by
  induction t generalizing z with
  | stop v =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    rfl
  | ask i next ih =>
    rw [Dialogue.logServe, Paid.seq] at hz
    obtain ⟨r, _, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    rw [Paid.send] at hs
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    simpa only [zero_add] using ih r.1 w hw

variable (G : SimpleGraph V) (hf : ∀ i, opOK i → f i = observe G i)
  {φ : StreamState V a → ℕ} (hφ : (run b a G c).Amortized φ)

include hf hφ in
/-- Each turn contributes one tick and writes at most one vertex. -/
theorem tick_count (k : ℕ) (x : StreamState V a) (m : ℕ) (y)
    (hy : y ∈ (record b c a f (fun _ => (0:ℕ)) 1 k x m).support) :
    y.1.1.2.length ≤ y.1.2 ∧ y.1.2 ≤ φ x + 2*y.2+1 := by
  induction k generalizing x m y with
  | zero =>
    have he : y = (((some false,[]),0),0) := by simpa [record,Paid.ret] using hy
    rw [he]
    simp
  | succ k ih =>
    rw [record] at hy
    obtain ⟨z,hz,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    have hzero := logServe_zero b c a f (schedule b c a x m) z hz
    rcases z with ⟨⟨_ | (_ | ⟨v,t⟩),r⟩,w⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      simp [show r = 0 from hzero]
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      simp [show r = 0 from hzero]
    · have hstep : (some (.inr (v,t)),w) ∈ ((run b a G c x).timeout m).support := by
        have he := Dialogue.logServe_eq (q := panel b c (a+2)) f (fun _ => (0:ℕ))
          (schedule b c a x m)
        rw [(schedule_ok b c a x m).serve_eq _ (pay G) (by
          intro i hi
          change ticket (f i) (debit i) = ticket (observe G i) (debit i)
          rw [hf i hi]), schedule_eq] at he
        rw [← he, Paid.send]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,hz,rfl⟩
      rw [Paid.timeout] at hstep
      obtain ⟨⟨q,u⟩,hu,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
      have hcredit : 1 + φ t ≤ φ x + 2*w := by
        split at he
        · cases he
          exact hφ _ _ _ _ hu
        · cases he
      obtain ⟨s,hs,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      obtain ⟨hlen,htick⟩ := ih t (m-w) s hs
      have hv : v.toList.length ≤ 1 := by cases v <;> simp
      simp only [Scribe.keep,List.length_append,show r = 0 from hzero,add_zero]
      exact ⟨by omega,by omega⟩

end PathPrinting.Forest.Arbor
