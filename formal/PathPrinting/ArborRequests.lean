module

public import PathPrinting.ArborPayCalls
public import PathPrinting.ArborLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)
  (f : ∀ i : Op b c (a+2), PMF (Output i))

private theorem logServe_requests {A : Type} (t : Micro b c (a+2) A) (p q m : ℕ)
    (hc : Credit t p q) (ht : Fits t m) (y)
    (hy : y ∈ (Dialogue.logServe (q := panel b c (a+2)) f
      (fun i => (1,coin i,0) : Op b c (a+2) → ℕ × ℕ × ℕ) t).support) :
    y.1.2.1 + q ≤ p + 2*y.2 + y.1.2.2.1 ∧ y.1.2.2.2 = 0 ∧ y.2 ≤ m := by
  induction t generalizing p m y with
  | stop x =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    change 0 + q ≤ p + 2*0 + 0 ∧ (0 : ℕ) = 0 ∧ 0 ≤ m
    exact ⟨by simpa using (show q ≤ p from hc), rfl, Nat.zero_le _⟩
  | ask i k ih =>
    rw [Dialogue.logServe,Paid.seq] at hy
    obtain ⟨z,hz,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    rw [ticket] at hz
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨hreq,htick,hcharge⟩ := ih x _ _ (hc.2 x) (ht.2 x) u hu
    have hi : 1 ≤ p + 2*debit i + coin i := hc.1
    have hd : debit i ≤ m := ht.1
    change (1 + u.1.2.1) + q ≤ p + 2*(debit i + u.2) + (coin i + u.1.2.2.1) ∧
      0 + u.1.2.2.2 = 0 ∧ debit i + u.2 ≤ m
    exact ⟨by omega, by simpa using htick, by omega⟩

/-- Every recorded request is charged to debit, a draw, or a turn opening. -/
theorem record_requests (h : ∀ x m, Credit (schedule b c a x m) 1 0)
    (k : ℕ) (x : StreamState V a) (m : ℕ) (y)
    (hy : y ∈ (record b c a f
      (fun i => (1,coin i,0) : Op b c (a+2) → ℕ × ℕ × ℕ) (0,0,1) k x m).support) :
    y.1.2.1 ≤ 2*y.2 + y.1.2.2.1 + y.1.2.2.2 := by
  induction k generalizing x m y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact Nat.zero_le _
  | succ k ih =>
    rw [record] at hy
    obtain ⟨z,hz,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    have hz' := logServe_requests b c a f (schedule b c a x m) 1 0 m
      (h x m) (schedule_fits b c a x m) z hz
    rcases z with ⟨⟨turn,r⟩,u⟩
    obtain ⟨hreq,_,hcharge⟩ := hz'
    change r.1 + 0 ≤ 1 + 2*u + r.2.1 at hreq
    change u ≤ m at hcharge
    rcases turn with _ | (_ | ⟨v,s⟩)
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      change 0 + r.1 ≤ 2*m + (0 + r.2.1) + (1 + r.2.2)
      omega
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      change 0 + r.1 ≤ 2*u + (0 + r.2.1) + (1 + r.2.2)
      omega
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      have hw' := ih s (m-u) w hw
      change 0 + r.1 + w.1.2.1 ≤
        2*(u + w.2) + (0 + r.2.1 + w.1.2.2.1) + (1 + r.2.2 + w.1.2.2.2)
      omega

end PathPrinting.Forest.Arbor
