module

public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting

structure Menu (Ω : Type) where
  Index : Type
  Answer : Index → Type
  read : (i : Index) → Ω → Answer i
  price : Index → ℕ

inductive Tree {Ω : Type} (q : Menu Ω) :
    {A : Type} → (Ω → A) → (Ω → ℕ) → Prop where
  | pure {A : Type} (a : A) : Tree q (fun _ => a) (fun _ => 0)
  | ask (i : q.Index) : Tree q (q.read i) (fun _ => q.price i)
  | bind {A B : Type} {f : Ω → A} {c : Ω → ℕ}
      (g : A → Ω → B) (d : A → Ω → ℕ)
      (h : Tree q f c) (hg : ∀ a, Tree q (g a) (d a)) :
      Tree q (fun w => g (f w) w) (fun w => c w + d (f w) w)
  | weaken {A : Type} {f : Ω → A} {c d : Ω → ℕ}
      (h : Tree q f c) (hle : ∀ w, c w ≤ d w) : Tree q f d

theorem Tree.map {Ω A B : Type} {q : Menu Ω} {f : Ω → A} {c : Ω → ℕ}
    (h : Tree q f c) (g : A → B) : Tree q (fun w => g (f w)) c := by
  simpa using Tree.bind (fun a _ => g a) (fun _ _ => 0) h
    (fun a => Tree.pure (g a))

private theorem Tree.truncate {Ω A : Type} {q : Menu Ω} {f : Ω → A}
    {c : Ω → ℕ} (h : Tree q f c) (M : ℕ) :
    ∃ g : Ω → Option A × ℕ, Tree q g (fun w => (g w).2) ∧
      ∀ w, (g w).2 ≤ min (c w) M ∧
        ((g w).1 = some (f w) ∨ (g w).1 = none ∧ M < c w) := by
  induction h generalizing M with
  | pure a =>
      refine ⟨fun _ => (some a, 0), Tree.pure _, ?_⟩
      simp
  | ask i =>
      by_cases hp : q.price i ≤ M
      · refine ⟨fun w => (some (q.read i w), q.price i), ?_, ?_⟩
        · exact (Tree.ask i).map (fun a => (some a, q.price i))
        · intro w
          simp [hp]
      · refine ⟨fun _ => (none, 0), Tree.pure _, ?_⟩
        intro w
        simp [Nat.lt_of_not_ge hp]
  | @bind A B f c g d h hg ih ihg =>
      obtain ⟨u, hu, hus⟩ := ih M
      choose v hv hvs using fun a n => ihg a n
      let next : (Option A × ℕ) → Ω → Option B × ℕ := fun x w =>
        match x.1 with
        | none => (none, 0)
        | some a => v a (M - x.2) w
      have hn (x : Option A × ℕ) :
          Tree q (next x) (fun w => (next x w).2) := by
        rcases x with ⟨o, n⟩
        cases o with
        | none => exact Tree.pure _
        | some a => exact hv a (M - n)
      let out : Ω → Option B × ℕ := fun w =>
        ((next (u w) w).1, (u w).2 + (next (u w) w).2)
      refine ⟨out, ?_, ?_⟩
      · exact Tree.bind (fun x w => ((next x w).1, x.2 + (next x w).2))
          (fun x w => (next x w).2) hu
          (fun x => (hn x).map (fun y => (y.1, x.2 + y.2)))
      · intro w
        have hw := hus w
        rcases huval : u w with ⟨o, n⟩
        cases o with
        | none =>
            simp [huval] at hw
            simp [out, next, huval]
            simp only [le_min_iff] at *
            omega
        | some a =>
            simp [huval] at hw
            rcases hw with ⟨hw, rfl⟩
            have hvw := hvs (f w) (M - n) w
            simp only [out, next, huval]
            constructor
            · have := hvw.1
              have := hw
              simp only [le_min_iff] at *
              omega
            · rcases hvw.2 with hs | ⟨hnone, hlarge⟩
              · exact Or.inl hs
              · right
                refine ⟨hnone, ?_⟩
                have := hw
                simp only [le_min_iff] at *
                omega
  | @weaken A f c d h hle ih =>
      obtain ⟨g, hg, hs⟩ := ih M
      refine ⟨g, hg, ?_⟩
      intro w
      have hw := hs w
      refine ⟨le_trans hw.1 (min_le_min (hle w) (le_refl M)), ?_⟩
      rcases hw.2 with h | ⟨h, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, lt_of_lt_of_le hc (hle w)⟩

theorem Tree.interrupt {Ω A : Type} {q : Menu Ω} {f : Ω → A} {c : Ω → ℕ}
    (h : Tree q (fun w => (f w,c w)) c) (M : ℕ) :
    Tree q (fun w => if c w ≤ M then (some (f w),c w) else (none,M))
      (fun w => min (c w) M) := by
  obtain ⟨g, hg, hs⟩ := h.truncate M
  let k : Option (A × ℕ) × ℕ → Option A × ℕ := fun x =>
    match x.1 with
    | none => (none, M)
    | some y => if y.2 ≤ M then (some y.1, y.2) else (none, M)
  have heq : (fun w => k (g w)) =
      (fun w => if c w ≤ M then (some (f w),c w) else (none,M)) := by
    funext w
    have hw := (hs w).2
    rcases hw with hsome | ⟨hnone, hlarge⟩
    · simp [k, hsome]
    · simp [k, hnone, Nat.not_le_of_gt hlarge]
  rw [← heq]
  exact (hg.map k).weaken (fun w => (hs w).1)

end PathPrinting
