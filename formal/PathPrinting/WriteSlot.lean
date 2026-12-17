module

public import PathPrinting.StepLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

theorem step_slot (x : Q.Control r L) (y : Q.Control r L) (out : List V) (bill : ℕ)
    (h : (some (y,out),bill) ∈ (D.step x).support) : out.length ≤ 1 := by
  rcases x with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [step] at h
    split at h
    · simp [Paid.ret] at h
      simp [h.1.2]
    split at h
    · unfold descend Paid.seq at h
      obtain ⟨a,ha,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨b,hb,h1⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨c,hc,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
      obtain ⟨d,hd,h2⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      unfold Paid.send at hd
      obtain ⟨e,he,h⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
      have h1' : b.1 = some (y,out) := congrArg Prod.fst h1
      have h2' := congrArg (fun p : Move Q r L × ℕ => p.1) h2
      dsimp only at h2'
      have hh := (congrArg Prod.fst h).trans (h2'.trans h1')
      dsimp at hh
      split at hh <;> simp_all
    · simp [Paid.ret] at h
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,s⟩
    · simp [step, Paid.ret] at h
    · simp [step, Paid.ret] at h
    · simp [step, Paid.ret] at h
      simp [h.1.2]
    · rw [step, sibling] at h
      unfold Paid.seq at h
      obtain ⟨a,ha,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨b,hb,h1⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      unfold Paid.send at hb
      obtain ⟨c,hc,h⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
      have h1' : b.1 = some (y,out) := congrArg Prod.fst h1
      have hh := (congrArg Prod.fst h).trans h1'
      dsimp at hh
      cases hc1 : c.1 with
      | none => simp [hc1] at hh
      | some p =>
        simp [hc1] at hh
        simp [← hh.2]

theorem guard_slot (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ)
    (y : Q.Control r L) (m : ℕ) (out : List V) (bill : ℕ)
    (h : (some (y,m,out),bill) ∈ (D.guard B write x n).support) :
    m ≤ B ∧ out.length ≤ 1 ∧ (write = false → out = []) := by
  unfold guard at h
  dsimp only at h
  split at h
  · rename_i hB
    unfold Paid.send at h
    obtain ⟨a,ha,h⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    rcases a with ⟨z,k⟩
    cases z with
    | none => simp at h
    | some p =>
      rcases p with ⟨z,o⟩
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
      refine ⟨hB, ?_, ?_⟩
      · cases write <;> simp_all [D.step_slot x z o k ha]
      · intro hw
        simp [hw]
  · simp [Paid.ret] at h

end PathPrinting.Forest.CutPlan.Meter
