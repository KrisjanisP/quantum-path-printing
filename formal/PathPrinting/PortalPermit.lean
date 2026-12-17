module

public import PathPrinting.PortalSetup

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Electrical SimpleGraph Balls Paid Inspection

def SmallDesk (c : Sheet) (n : ℕ) : Desk (Fin n) (c.Seed n) → Prop
  | .boot _ _ => True
  | .todo es arcs => es.length ≤ c.w ∧ arcs.length ≤ width c.w
  | .run es arcs _ k st =>
    es.length ≤ c.w ∧ arcs.length ≤ width c.w ∧ k ≤ c.ticks n ∧ Gauge.Small c.B c.l st

def SmallStage (c : Sheet) (n : ℕ) (P : Settings) : Stage c n P → Prop
  | none => True
  | some (_,t) => SmallDesk c n t

variable {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n)

/-- Every continuing desk tick preserves the storage bounds, without assuming
that routing or replay readings are correct. -/
theorem step_small (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    {t t' : Desk (Fin n) (c.Seed n)} {v : Option (Fin n)} {j : ℕ}
    (ht : SmallDesk c n t) (h : (.inr (v,t'),j) ∈ (step s C G t).support) :
    SmallDesk c n t' := by
  cases t with
  | boot a b =>
    rw [step, Paid.send] at h
    obtain ⟨⟨p,_⟩,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have he' : beginPlan c.w p = .inr (v,t') := congrArg Prod.fst he
    cases p with
    | none => simp [beginPlan] at he'
    | some p =>
      by_cases hp : Compact c.w p
      · rw [beginPlan, ite_eq_left hp] at he'
        cases he'
        exact hp
      · simp [beginPlan, hp] at he'
  | todo es arcs =>
    cases arcs with
    | nil => simp [step, Paid.ret] at h
    | cons arc rest =>
      have hrest : rest.length ≤ width c.w := (Nat.le_succ _).trans ht.2
      rcases arc with ⟨u,v',_ | z⟩
      · rw [step] at h
        have he := (PMF.mem_support_pure_iff _ _).mp h
        cases he
        exact ⟨ht.1,hrest⟩
      · rw [step] at h
        have he := (PMF.mem_support_pure_iff _ _).mp h
        cases he
        exact ⟨ht.1,hrest,le_rfl,(s.machine C (sub G es) z).small_beginAt c.l u v'⟩
  | run es rest z k st =>
    cases k with
    | zero => simp [step, Paid.ret] at h
    | succ k =>
      obtain ⟨hes,hrest,hk,hst⟩ := ht
      rw [step, Paid.send] at h
      obtain ⟨⟨r,_⟩,hr,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      have he' : Scribe.enter (Desk.run es rest z k) (.todo es rest) r = .inr (v,t') :=
        congrArg Prod.fst he
      rcases r with (_ | _) | ⟨v',st'⟩
      · simp [Scribe.enter] at he'
      · rw [Scribe.enter] at he'
        cases he'
        exact ⟨hes,hrest⟩
      · rw [Scribe.enter] at he'
        cases he'
        exact ⟨hes,hrest,Nat.le_of_succ_le hk,(s.machine C (sub G es) z).small_replay hst hr⟩

/-- Calibration installs a fresh desk; later ticks preserve its bounds. -/
theorem program_small (P : Settings) (d : Fin n → ℕ) (G : SimpleGraph (Fin n))
    (x y a b : Fin n) {t t' : Stage c n P} {v : Option (Fin n)} {j : ℕ}
    (ht : SmallStage c n P t) (h : (.inr (v,t'),j) ∈ (program s P d G x y a b t).support) :
    SmallStage c n P t' := by
  rcases t with _ | ⟨i,t⟩
  · rw [program, Paid.send] at h
    obtain ⟨⟨z,_⟩,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    cases he
    trivial
  · rw [program, Paid.send] at h
    obtain ⟨⟨r,_⟩,hr,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have he' : Scribe.liftTick (fun u => some (i,u)) r = .inr (v,t') := congrArg Prod.fst he
    rcases r with b' | ⟨v',u⟩
    · simp [Scribe.liftTick] at he'
    · rw [Scribe.liftTick] at he'
      cases he'
      exact step_small s (dial P d i) G ht hr

end PathPrinting.Blocks.Portal
