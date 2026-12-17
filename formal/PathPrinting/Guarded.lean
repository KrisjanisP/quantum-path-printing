module

public import PathPrinting.Machine
public import PathPrinting.Visits

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Calls

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

def charge (Q : CutPlan G) (ts : List (ℕ × V)) :=
  (ts.map (fun a => Q.H a.1)).sum

variable (C : Q.Calls r L)

def guardStep (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ) :
    Option (Q.Control r L × ℕ × List V) :=
  let m := n + charge Q x.visit
  if m ≤ B then (C.step x).map fun (y, out) => (y, m, if write then out else [])
  else none

inductive Guarded (B : ℕ) (write : Bool) :
    Q.Control r L → ℕ → Q.Control r L → ℕ → List V → List (ℕ × V) → Prop
  | done (a n) : Guarded B write a n a n [] []
  | more {a b d n m k out head ts}
      (step : C.guardStep B write a n = some (b,m,head))
      (rest : Guarded B write b m d k out ts) :
      Guarded B write a n d k (head ++ out) (a.visit ++ ts)

variable {C} {x y : Q.Control r L} {out : List V} {ts : List (ℕ × V)}
  {n B : ℕ}

private lemma charge_append (a b : List (ℕ × V)) :
    charge Q (a ++ b) = charge Q a + charge Q b := by
  simp [charge]

theorem Run.within (h : C.Run x y out ts) (write : Bool)
    (hb : n + charge Q ts ≤ B) :
    C.Guarded B write x n y (n + charge Q ts) (if write then out else []) ts := by
  induction h generalizing n with
  | done a => simpa [charge] using (Guarded.done (C := C) (B := B) (write := write) a n)
  | @more a b d out head ts step rest ih =>
    rw [charge_append] at hb
    have hb' : n + charge Q a.visit ≤ B := by omega
    have ht : n + charge Q a.visit + charge Q ts ≤ B := by omega
    have hs : C.guardStep B write a n =
        some (b, n + charge Q a.visit, if write then head else []) := by
      simp [guardStep, hb', step]
    have hr := ih ht
    have hh := Guarded.more hs hr
    cases write <;> simpa [charge_append, Nat.add_assoc] using hh

private theorem Run.first_over (h : C.Run x y out ts) (hn : n ≤ B)
    (hb : B < n + charge Q ts) :
    ∃ b us vs rest, ts = us ++ b.visit ++ rest ∧ C.Run x b vs us ∧
      n + charge Q us ≤ B ∧ B < n + charge Q us + charge Q b.visit := by
  induction h generalizing n with
  | done a => simp [charge] at hb; omega
  | @more a b d out head ts step rest ih =>
    rw [charge_append] at hb
    by_cases ha : B < n + charge Q a.visit
    · refine ⟨a, [], [], ts, ?_, Run.done a, ?_, ?_⟩
      · simp
      · simpa [charge] using hn
      · simpa [charge] using ha
    · have hna : n + charge Q a.visit ≤ B := by omega
      have hba : B < (n + charge Q a.visit) + charge Q ts := by omega
      obtain ⟨z, us, vs, tail, heq, hr, hle, hgt⟩ := ih hna hba
      refine ⟨z, a.visit ++ us, head ++ vs, tail, ?_, Run.more step hr, ?_, ?_⟩
      · simp [heq, List.append_assoc]
      · rw [charge_append]; omega
      · rw [charge_append]; omega

theorem Run.over (h : C.Run x y out ts) (write : Bool) (hn : n ≤ B)
    (hb : B < n + charge Q ts) :
    ∃ b us vs rest, ts = us ++ b.visit ++ rest ∧ C.Run x b vs us ∧
      C.Guarded B write x n b (n + charge Q us) (if write then vs else []) us ∧
      n + charge Q us ≤ B ∧ B < n + charge Q us + charge Q b.visit ∧
      C.guardStep B write b (n + charge Q us) = none ∧ b.phase = .enter := by
  obtain ⟨b, us, vs, rest, heq, hr, hle, hgt⟩ := h.first_over hn hb
  refine ⟨b, us, vs, rest, heq, hr, hr.within write hle, hle, hgt, ?_, ?_⟩
  · simp [guardStep, Nat.not_le.mpr hgt]
  · cases b with
    | mk phase frames stamps pin =>
      cases phase with
      | enter => rfl
      | back => simp [Control.visit, charge] at hgt hle; omega

end PathPrinting.Forest.CutPlan.Calls
