module

public import PathPrinting.ArborLift
public import PathPrinting.ArborFees

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) (a : ℕ)
  (f : ∀ i : Op b c (a+2), PMF (Output i))

section
variable {M : Type} [AddMonoid M] (fee : Op b c (a+2) → M) (opening : M)

/-- Record the physical counts alongside the stream and logical charge. -/
def record : ℕ → StreamState V a → ℕ → Paid ((Option Bool × List V) × M)
  | 0, _, _ => Paid.ret ((some false,[]),0)
  | k+1, x, m =>
      (Dialogue.logServe (q := panel b c (a+2)) f fee (schedule b c a x m)).bind fun z =>
        match z.1.1 with
        | none => PMF.pure (((none,[]),opening+z.1.2),m)
        | some (.inl h) => PMF.pure (((some h,[]),opening+z.1.2),z.2)
        | some (.inr (v,y)) =>
          (record k y (m-z.2)).map
            (fun w => ((Scribe.keep v w.1.1,opening+z.1.2+w.1.2),z.2+w.2))

theorem record_eq (k : ℕ) (x : StreamState V a) (m : ℕ) :
    (record b c a f fee opening k x m).send Prod.fst =
      execute b c a (fun i => ticket (f i) (debit i)) k x m := by
  induction k generalizing x m with
  | zero => simp only [record,execute,Paid.send_ret]
  | succ k ih =>
    have hs := Dialogue.logServe_eq (q := panel b c (a+2)) f fee (schedule b c a x m)
    rw [record,execute,Paid.send,PMF.map_bind,← hs,Paid.send,PMF.bind_map]
    congr 1
    funext z
    rcases z with ⟨⟨_ | (_ | ⟨v,y⟩),r⟩,u⟩
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    · have h := ih y (m-u)
      simp only [Paid.send] at h
      simp only [Function.comp_def,PMF.map_comp]
      rw [← h,PMF.map_comp]
      rfl

theorem record_map {N : Type} [AddMonoid N] (g : M →+ N)
    (k : ℕ) (x : StreamState V a) (m : ℕ) :
    (record b c a f fee opening k x m).send (fun z => (z.1,g z.2)) =
      record b c a f (fun i => g (fee i)) (g opening) k x m := by
  induction k generalizing x m with
  | zero => simp only [record,Paid.send_ret,map_zero]
  | succ k ih =>
    have hs := Dialogue.logServe_map (q := panel b c (a+2)) f fee g (schedule b c a x m)
    rw [record,record,Paid.send,PMF.map_bind,← hs,Paid.send,PMF.bind_map]
    congr 1
    funext z
    rcases z with ⟨⟨_ | (_ | ⟨v,y⟩),r⟩,u⟩
    · simp [PMF.pure_map]
    · simp [PMF.pure_map]
    · simp only [Function.comp_def,PMF.map_comp]
      rw [← ih y (m-u),Paid.send,PMF.map_comp]
      simp only [Function.comp_def,map_add]

private theorem logServe_charge {A : Type} (t : Micro b c (a+2) A) (m : ℕ)
    (ht : Fits t m) : Paid.Bound (Dialogue.logServe (q := panel b c (a+2)) f fee t) m := by
  induction t generalizing m with
  | stop x => exact Paid.ret_bound _ _
  | ask i next ih =>
    have hi : debit i ≤ m := ht.1
    have hp : Paid.Bound (ticket (f i) (debit i)) (debit i) := by
      intro y hy
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact le_rfl
    rw [Dialogue.logServe]
    exact (hp.seq (fun x => (ih x (m-debit i) (ht.2 x)).send _)).weaken
      (Nat.add_sub_of_le hi).le

end

variable (fee : Op b c (a+2) → Reader.Counts)
abbrev meter := record b c a f fee 0

theorem meter_bound (C : Reader.Counts) (hc : ∀ i, opOK i → fee i ≤ debit i • C)
    (k : ℕ) (x : StreamState V a) (m : ℕ) (y : ((Option Bool × List V) × Reader.Counts) × ℕ)
    (hy : y ∈ (meter b c a f fee k x m).support) : y.1.2 ≤ y.2 • C := by
  induction k generalizing x m y with
  | zero =>
    have he : y = (((some false,[]),0),0) := by simpa [meter,record,Paid.ret] using hy
    rw [he]
    simp
  | succ k ih =>
    rw [meter,record] at hy
    simp only [zero_add] at hy
    obtain ⟨z,hz,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    have hb := Dialogue.logServe_bound (q := panel b c (a+2)) f fee (schedule b c a x m)
      C ((schedule_ok b c a x m).weaken hc) z hz
    have hu := logServe_charge b c a f fee (schedule b c a x m) m
      (schedule_fits b c a x m) z hz
    rcases z with ⟨⟨_ | (_ | ⟨v,s⟩),r⟩,u⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hb.trans (show u • C ≤ m • C from
        ⟨nsmul_le_nsmul_left (Nat.zero_le C.1) hu,nsmul_le_nsmul_left (Nat.zero_le C.2) hu⟩)
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact hb
    · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      have h := ih s (m-u) w hw
      change r + w.1.2 ≤ (u + w.2) • C
      rw [add_smul]
      exact ⟨Nat.add_le_add hb.1 h.1,Nat.add_le_add hb.2 h.2⟩

end PathPrinting.Forest.Arbor
