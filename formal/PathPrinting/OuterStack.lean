module

public import PathPrinting.OuterProgram

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Paid

variable {V E : Type} {M : E → Type}

/-- Every pending call reserves two additional stack entries per remaining level. -/
def FitsStack (d : ℕ) : List (Frame V E) → Prop
  | [] => True
  | .call k _ _ :: rest => rest.length+1+2*k ≤ 2*d+1 ∧ FitsStack d rest
  | .submit .. :: rest => rest.length+1 ≤ 2*d+1 ∧ FitsStack d rest

theorem FitsStack.size {d : ℕ} {st : List (Frame V E)} (h : FitsStack d st) :
    st.length ≤ 2*d+1 := by
  cases st with
  | nil => simp
  | cons f rest =>
    cases f with
    | call k x y =>
      have hlen := h.1
      simp only [List.length_cons]
      omega
    | submit e x y a b => exact h.1

theorem FitsStack.call_le {d k : ℕ} {st : List (Frame V E)} {x y : V}
    (h : FitsStack d st) (hm : Frame.call k x y ∈ st) : k ≤ d := by
  induction st with
  | nil => simp at hm
  | cons f rest ih =>
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
      have hlen := h.1
      omega
    · apply ih _ hm
      cases f <;> exact h.2

def Small (c : Engine V E M) (d : ℕ) (R : ∀ e, M e → Prop) : Work V E M → Prop
  | .start k .. => k ≤ d
  | .loop st => FitsStack d st
  | .run st e _ _ _ _ m z => FitsStack d st ∧ m ≤ c.limit e ∧ R e z

/-- Every supported continuing tick preserves the stack, fuel and ink-state bounds. -/
theorem step_small [DecidableEq V] (c : Engine V E M) (d : ℕ) (R : ∀ e, M e → Prop)
    (h0 : ∀ e, R e (c.beginAt e))
    (hs : ∀ e x y a b z v z' j, R e z →
      (.inr (v,z'),j) ∈ (c.ink e x y a b z).support → R e z')
    {t t' : Work V E M} {v : Option V} {j : ℕ}
    (ht : Small c d R t) (h : (.inr (v,t'),j) ∈ (c.step t).support) :
    Small c d R t' := by
  cases t with
  | start k x y =>
    rw [Engine.step] at h
    have he := (PMF.mem_support_pure_iff _ _).mp h
    cases he
    have hk : k ≤ d := ht
    change 0+1+2*k ≤ 2*d+1 ∧ True
    exact ⟨by omega, trivial⟩
  | loop st =>
    cases st with
    | nil => simp [Engine.step, Paid.ret] at h
    | cons f rest =>
      cases f with
      | call k x y =>
        obtain ⟨hlen,hrest⟩ := ht
        cases k with
        | zero =>
          by_cases hxy : x = y
          · rw [Engine.step, ite_eq_left hxy] at h
            have he := (PMF.mem_support_pure_iff _ _).mp h
            cases he
            exact hrest
          · simp [Engine.step, hxy, Paid.ret] at h
        | succ k =>
          by_cases hxy : x = y
          · rw [Engine.step, ite_eq_left hxy] at h
            have he := (PMF.mem_support_pure_iff _ _).mp h
            cases he
            exact hrest
          · rw [Engine.step, ite_eq_right hxy, Paid.send] at h
            obtain ⟨⟨p,_⟩,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
            have he' : Engine.dispatch k x y rest p = .inr (v,t') := congrArg Prod.fst he
            rcases p with _ | ⟨e,a,b⟩
            · simp [Engine.dispatch] at he'
            · rw [Engine.dispatch] at he'
              cases he'
              -- The two extra entries use the reserve released by decreasing the depth.
              simp only [Small, FitsStack, List.length_cons]
              refine ⟨?_, ?_, ?_, hrest⟩ <;> omega
      | submit e x y a b =>
        rw [Engine.step] at h
        have he := (PMF.mem_support_pure_iff _ _).mp h
        cases he
        exact ⟨ht.2, le_rfl, h0 e⟩
  | run st e x y a b m z =>
    cases m with
    | zero => simp [Engine.step, Paid.ret] at h
    | succ m =>
      obtain ⟨hst,hm,hz⟩ := ht
      rw [Engine.step, Paid.send] at h
      obtain ⟨⟨r,i⟩,hr,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      have he' : Scribe.enter (Work.run st e x y a b m) (.loop st) r = .inr (v,t') :=
        congrArg Prod.fst he
      rcases r with (_ | _) | ⟨v',z'⟩
      · simp [Scribe.enter] at he'
      · rw [Scribe.enter] at he'
        cases he'
        exact hst
      · rw [Scribe.enter] at he'
        cases he'
        exact ⟨hst, Nat.le_of_succ_le hm, hs e x y a b z _ z' i hz hr⟩

end PathPrinting.Blocks.Outer
