module

public import PathPrinting.ArborSeeds
public import PathPrinting.ArborLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)
  (f : ∀ i : Op b c (a+2), PMF (Output i))

theorem allows_bound {A : Type} (t : Micro b c (a+2) A) (j : ℕ) (g : A → ℕ)
    (h : Allows t j g) (y) (hy : y ∈ (Dialogue.logServe (q := panel b c (a+2)) f coin t).support) :
    y.1.2 + g y.1.1 ≤ j := by
  induction t generalizing j y with
  | stop x =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact (zero_add _).le.trans h
  | ask i k ih =>
    rw [Dialogue.logServe,Paid.seq] at hy
    obtain ⟨z,_,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    change coin i + u.1.2 + g u.1.1 ≤ j
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (ih z.1 _ (h.2 z.1) u hu) _).trans (Nat.add_sub_of_le h.1).le

/-- Every attempt consumes one tape pair. Even a failed root probe or
an interrupted rehearsal cannot restore a spent pair. -/
theorem record_coins (k : ℕ) (x : StreamState V a) (m : ℕ) (y)
    (hy : y ∈ (record b c a f coin 0 k x m).support) : y.1.2 ≤ stock x := by
  induction k generalizing x m y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact Nat.zero_le _
  | succ k ih =>
    rw [record] at hy
    obtain ⟨z,hz,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    have h := allows_bound b c a f (schedule b c a x m) _ _ (schedule_allows b c a x m) z hz
    rcases z with ⟨⟨_ | (_ | ⟨v,s⟩),r⟩,u⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      simpa only [left,zero_add,add_zero] using h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      simpa only [left,zero_add,add_zero] using h
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      change 0+r+z.1.2 ≤ stock x
      rw [zero_add]
      exact (Nat.add_le_add_left (ih s (m-u) z hz) r).trans h

end PathPrinting.Forest.Arbor
