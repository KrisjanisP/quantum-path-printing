module

public import PathPrinting.FinitePlan

@[expose] public section
noncomputable section
namespace PathPrinting.Plan

variable {P : Pricing} {A : Type} {d : ℕ} (M : Plan P A d)

def Active (M : Plan P A d) : ℕ → Register d → Prop
  | 0, _ => True
  | k+1, s =>
    match M.step s with
    | .halt _ => True
    | .spend w s' => 0 < w ∧ M.Active k s'
    | .ask p w _ next => 0 < w ∧ ∀ x ∈ p.support, M.Active k (next x)

inductive Trip : Register d → A → ℕ → ℕ → Prop where
  | halt {s a} (h : M.step s = .halt a) : Trip s a 0 1
  | spend {s s' a w v n} (h : M.step s = .spend w s')
      (t : Trip s' a v n) : Trip s a (w + v) (n + 1)
  | ask {Y : Type} {s a w v n} (p : PMF Y) (ok : P Y p w)
      (next : Y → Register d) (x : Y) (h : M.step s = .ask p w ok next)
      (hx : x ∈ p.support) (t : Trip (next x) a v n) :
      Trip s a (w + v) (n + 1)

theorem Trip.bound {s a w n k m} (t : M.Trip s a w n)
    (hs : M.Safe k s m) (ha : M.Active k s) : n ≤ w + 1 ∧ w ≤ m := by
  induction t generalizing k m with
  | halt h =>
    cases k with
    | zero => simp [Safe] at hs
    | succ k => simp
  | spend h t ih =>
    cases k with
    | zero => simp [Safe] at hs
    | succ k =>
      simp only [Safe, h] at hs
      simp only [Active, h] at ha
      have hh := ih hs.2 ha.2
      omega
  | ask p ok next x h hx t ih =>
    cases k with
    | zero => simp [Safe] at hs
    | succ k =>
      simp only [Safe, h] at hs
      simp only [Active, h] at ha
      have hh := ih (hs.2 x hx) (ha.2 x hx)
      omega

theorem support_iff_trip {k s m a w} (hs : M.Safe k s m) :
    (some a, w) ∈ (M.execute k s).support ↔ ∃ n, M.Trip s a w n := by
  induction k generalizing s m a w with
  | zero => simp [Safe] at hs
  | succ k ih =>
    cases hstep : M.step s with
    | halt b =>
      simp only [Safe, hstep] at hs
      simp only [execute, hstep, Paid.ret, PMF.mem_support_pure_iff, Prod.mk.injEq,
        Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨1, .halt hstep⟩
      · rintro ⟨n, t⟩
        cases t with
        | halt h => cases hstep.symm.trans h; exact ⟨rfl, rfl⟩
        | spend h _ => cases hstep.symm.trans h
        | ask _ _ _ _ h _ _ => cases hstep.symm.trans h
    | spend c s' =>
      simp only [Safe, hstep] at hs
      simp only [execute, hstep, Paid.seq]
      constructor
      · intro hh
        obtain ⟨z, hz, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
        have hz' : z = ((), c) := by simpa using hz
        subst z
        obtain ⟨⟨o,v⟩, hv, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨n, ht⟩ := (ih hs.2).mp hv
        exact ⟨n+1, .spend hstep ht⟩
      · rintro ⟨n, t⟩
        cases t with
        | halt h => cases hstep.symm.trans h
        | spend h ht =>
          cases hstep.symm.trans h
          apply (PMF.mem_support_bind_iff _ _ _).mpr
          refine ⟨((),c), by simp, ?_⟩
          apply (PMF.mem_support_map_iff _ _ _).mpr
          exact ⟨_, (ih hs.2).mpr ⟨_, ht⟩, rfl⟩
        | ask _ _ _ _ h _ _ => cases hstep.symm.trans h
    | ask p c ok next =>
      simp only [Safe, hstep] at hs
      simp only [execute, hstep, Paid.seq, ticket, PMF.bind_map]
      constructor
      · intro hh
        obtain ⟨x, hx, hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh
        obtain ⟨⟨o,v⟩, hv, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨n, ht⟩ := (ih (hs.2 x hx)).mp hv
        exact ⟨n+1, .ask p ok next x hstep hx ht⟩
      · rintro ⟨n, t⟩
        cases t with
        | halt h => cases hstep.symm.trans h
        | spend h _ => cases hstep.symm.trans h
        | ask p' ok' next' x h hx ht =>
          cases hstep.symm.trans h
          apply (PMF.mem_support_bind_iff _ _ _).mpr
          refine ⟨x, hx, ?_⟩
          apply (PMF.mem_support_map_iff _ _ _).mpr
          exact ⟨_, (ih (hs.2 x hx)).mpr ⟨_, ht⟩, rfl⟩

end PathPrinting.Plan
