module

public import PathPrinting.Machine
public import PathPrinting.Visits

@[expose] public section
namespace PathPrinting.Forest.CutPlan.Calls

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (C : Q.Calls r L)

def drive : ℕ → Q.Control r L → Option (Q.Control r L × List V × List (ℕ × V))
  | 0, x => some (x, [], [])
  | n+1, x => do
    let (y, head) ← C.step x
    let (z, out, ts) ← drive n y
    pure (z, head ++ out, x.visit ++ ts)

def potential (x : Q.Control r L) : ℕ :=
  x.frames.length + (match x.phase with | .back => 1 | .enter => 0)

lemma step_ticks {x y : Q.Control r L} {out : List V}
    (h : C.step x = some (y,out)) :
    1 + potential y = 2 * x.visit.length + potential x := by
  classical
  rcases x with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    simp only [step] at h
    split at h
    · cases h
      simp [potential, Control.visit]; omega
    · split at h
      · split at h
        · cases h
          simp [potential, Control.visit]; omega
        · contradiction
      · contradiction
  | back =>
    cases s with
    | nil => simp [step] at h
    | cons f s =>
      rcases f with ⟨n,code⟩
      cases n with
      | zero => simp [step] at h
      | succ n =>
        cases n with
        | zero =>
          simp only [step, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,_⟩ := h
          simp [potential, Control.visit]; omega
        | succ n =>
          simp only [step] at h
          cases hc : C.cross s A x with
          | none => simp [hc] at h
          | some e =>
            simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl,_⟩ := h
            simp [potential, Control.visit]; omega

theorem Run.ticks {x y : Q.Control r L} {out : List V} {ts : List (ℕ × V)}
    (h : C.Run x y out ts) :
    ∃ n, C.drive n x = some (y,out,ts) ∧
      n + potential y = 2 * ts.length + potential x := by
  induction h with
  | done a => exact ⟨0,rfl,by simp⟩
  | @more a b d out head ts hs rest ih =>
    obtain ⟨n,hn,ht⟩ := ih
    refine ⟨n+1, ?_, ?_⟩
    · simp [drive, hs, hn]
    · have hstep := C.step_ticks hs
      simp only [List.length_append]
      omega

theorem Run.clean_ticks {x y : Q.Control r L} {out : List V} {ts : List (ℕ × V)}
    (h : C.Run x y out ts) (hx : x.phase = .enter) (hxf : x.frames = [])
    (hy : y.phase = .back) (hyf : y.frames = []) :
    ∃ n, C.drive n x = some (y,out,ts) ∧ n+1 = 2*ts.length := by
  obtain ⟨n,hn,ht⟩ := h.ticks C
  exact ⟨n,hn,by simpa [potential, hx, hxf, hy, hyf] using ht⟩

end PathPrinting.Forest.CutPlan.Calls

namespace PathPrinting.Forest.CutPlan

theorem Visits.length_le {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
    {σ : Q.Seeds} {ts : List (ℕ × V)} (h : Q.Visits σ 0 Q.route ts) :
    ts.length ≤ (Q.m+1)*Fintype.card V := by
  classical
  let E := h.entries
  have hinj : Function.Injective (fun i : Fin ts.length => (E.level i,E.pin i)) := by
    intro i j he
    have hl := congrArg Prod.fst he
    have hp := congrArg Prod.snd he
    change E.pin i = E.pin j at hp
    apply E.unique i j hl
    rw [hp]
  simpa using Fintype.card_le_of_injective (fun i : Fin ts.length => (E.level i,E.pin i)) hinj

end PathPrinting.Forest.CutPlan
