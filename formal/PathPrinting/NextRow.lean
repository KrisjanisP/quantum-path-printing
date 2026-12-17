module

public import PathPrinting.ExecutionLog

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan
open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  {C : Q.Calls r L} {a b d : Q.Control r L} {out out' : List V} {ts ts' : List (ℕ × V)}

private theorem suffix (h : C.Run a b out ts) (full : C.Run a d out' ts')
    (halt : C.step d = none) :
    ∃ rest restOut, ts ++ rest = ts' ∧ out ++ restOut = out' ∧ C.Run b d restOut rest := by
  induction h generalizing ts' out' with
  | done => exact ⟨_,_,rfl,rfl,full⟩
  | @more a b y out head ts he _ ih =>
    cases full with
    | done => rw [halt] at he; contradiction
    | more step rest =>
      rw [he] at step
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj step)
      obtain ⟨t,o,ht,ho,hr⟩ := ih rest
      exact ⟨t,o,by simpa only [List.append_assoc] using congrArg (a.visit ++ ·) ht,
        by simpa only [List.append_assoc] using congrArg (head ++ ·) ho,hr⟩

private theorem step_pin (h : C.step a = some (b,out)) : b.pin = a.pin ∨ b.pin ∈ out := by
  rcases a with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    simp only [Calls.step] at h
    split at h
    · cases h; exact Or.inl rfl
    · split at h
      · split at h
        · cases h; exact Or.inl rfl
        · contradiction
      · contradiction
  | back =>
    rcases s with _ | ⟨_ | _ | n,t⟩
    · contradiction
    · contradiction
    · cases h; exact Or.inl rfl
    · simp only [Calls.step,Option.map_eq_some_iff] at h
      obtain ⟨⟨u,v⟩,_,he⟩ := h
      cases he
      exact Or.inr (by simp)

private theorem run_pin (h : C.Run a b out ts) : b.pin = a.pin ∨ b.pin ∈ out := by
  induction h with
  | done => exact Or.inl rfl
  | more step rest ih =>
    rcases ih with he | hm
    · rw [he]; rcases step_pin step with he | hm
      · exact Or.inl he
      · exact Or.inr (List.mem_append_left _ hm)
    · exact Or.inr (List.mem_append_right _ hm)

variable [Fintype V] {σ : Q.Seeds} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {B m : ℕ} {write : Bool}

theorem Answers.Correct.next_row (hR : R.Correct σ f c τ)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    b.pin ∈ Q.route.support ∧ (∀ key ∈ b.visit, key ∉ ts) := by
  obtain ⟨o,hraw,_,_,_⟩ := h.erase (Nat.zero_le _)
  obtain ⟨fullOut,fullTs,full,hout,_,hv,_⟩ := (hR.exact hQ hr hc ht).ordered hQ hr hs hm
  have halt : (R.calls σ f).step (Q.stop r L) = none := by simp [stop, Calls.step]
  obtain ⟨rest,restOut,hts,ho,hrun⟩ := suffix hraw full halt
  constructor
  · rcases run_pin hraw with hp | hp
    · rw [hp]; exact Q.route.start_mem_support
    · have hp' : b.pin ∈ fullOut := by rw [← ho]; exact List.mem_append_left _ hp
      rw [← hout]; exact List.mem_cons_of_mem _ hp'
  · have hn : fullTs.Nodup := List.Nodup.of_map _ hv.nodup
    rw [← hts] at hn
    have dis := (List.nodup_append.mp hn).2.2
    intro key hk hkey
    apply dis key hkey key
    · cases hrun with
      | done => simp [stop, Control.visit] at hk
      | more step run => exact List.mem_append_left _ hk
    · rfl
end PathPrinting.Forest.CutPlan
