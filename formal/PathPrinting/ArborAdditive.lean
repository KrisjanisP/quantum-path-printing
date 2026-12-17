module

public import PathPrinting.ArborLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)
  (f : ∀ i : Op b c (a+2), PMF (Output i))

private theorem logServe_closed {M : Type} [AddMonoid M] (fee : Op b c (a+2) → M)
    (P : M → Prop) (hz : P 0) (hadd : ∀ u v, P u → P v → P (u+v))
    (hf : ∀ i, opOK i → P (fee i)) {A : Type} (t : Micro b c (a+2) A)
    (ht : t.Uses opOK) (y)
    (hy : y ∈ (Dialogue.logServe (q := panel b c (a+2)) f fee t).support) : P y.1.2 := by
  induction t generalizing y with
  | stop v =>
    have he : y = ((v,0),0) := by simpa [Dialogue.logServe,Paid.ret] using hy
    rw [he]
    exact hz
  | ask i next ih =>
    rw [Dialogue.logServe] at hy
    obtain ⟨r,hr,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨z,hz',rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz'
    rw [ticket] at hr
    obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact hadd _ _ (hf i ht.1) (ih v (ht.2 v) w hw)

/-- Every supported record stays in a predicate closed under addition. -/
theorem record_closed {M : Type} [AddMonoid M] (fee : Op b c (a+2) → M)
    (opening : M) (P : M → Prop) (hz : P 0) (hp : P opening)
    (hadd : ∀ u v, P u → P v → P (u+v)) (hf : ∀ i, opOK i → P (fee i))
    (k : ℕ) (x : StreamState V a) (m : ℕ) (y)
    (hy : y ∈ (record b c a f fee opening k x m).support) : P y.1.2 := by
  induction k generalizing x m y with
  | zero =>
    have he : y = (((some false,[]),0),0) := by simpa [record,Paid.ret] using hy
    rw [he]
    exact hz
  | succ k ih =>
    rw [record] at hy
    obtain ⟨z,hz',hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    have h := logServe_closed b c a f fee P hz hadd hf (schedule b c a x m)
      (schedule_ok b c a x m) z hz'
    have hopen := hadd opening z.1.2 hp h
    rcases z with ⟨⟨_ | (_ | ⟨v,s⟩),r⟩,u⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hopen
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hopen
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact hadd _ _ hopen (ih s (m-u) w hw)

end PathPrinting.Forest.Arbor
