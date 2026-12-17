module

public import PathPrinting.CutGate

@[expose] public section
namespace PathPrinting.Electrical.CutSweep
open Physical

/-- Comparison scratch, edge flags, merge scratch and output. All comparisons
use the same first scratch register. -/
abbrev Work (b k : ℕ) := Word (b+1) × Word k × Word (k+1) × Bool

def clean (b k : ℕ) (f : Word k) (t : Bool) : Work b k :=
  (fun _ => false, f, fun _ => false, t)

inductive Gate (b k : ℕ)
  | neg (i : Fin k)
  | hit (i : Fin k) (g : Ripple.Gate b)
  | out
  | merge (g : Ripple.Gate k)

variable {b k : ℕ}

def Gate.act : Gate b k → Word b → Work b k → Work b k
  | .neg i, _, s =>
    (s.1, Function.update s.2.1 i (!s.2.1 i), s.2.2)
  | .hit i g, x, s =>
    let r := g.act (indexBits b x, s.1, s.2.1 i)
    (r.2.1, Function.update s.2.1 i r.2.2, s.2.2)
  | .out, _, s => (s.1, s.2.1, s.2.2.1, !s.2.2.2)
  | .merge g, _, s =>
    let r := g.act (indexBits k s.2.1, s.2.2.1, s.2.2.2)
    (s.1, s.2.1, r.2)

private theorem ripple_act_twice (g : Ripple.Gate b) (s : Ripple.Label b) :
    g.act (s.1, (g.act s).2) = s := by
  rw [← CutGate.unchanged g s]
  exact g.act_involutive s

private theorem Gate.act_involutive (g : Gate b k) (x : Word b) (s : Work b k) :
    g.act x (g.act x s) = s := by
  cases g with
  | neg i => simp [act, Function.update_idem]
  | hit i g =>
    let y : Ripple.Label b := (indexBits b x, s.1, s.2.1 i)
    simp only [act, Function.update_self, Function.update_idem]
    change ((g.act (y.1, (g.act y).2)).2.1,
      Function.update s.2.1 i (g.act (y.1, (g.act y).2)).2.2, s.2.2) = s
    rw [ripple_act_twice]
    simp [y]
  | out => simp [act]
  | merge g =>
    let y : Ripple.Label k := (indexBits k s.2.1, s.2.2.1, s.2.2.2)
    change (s.1, s.2.1, (g.act (y.1, (g.act y).2)).2) = s
    rw [ripple_act_twice]

def run (p : List (Gate b k)) (x : Word b) (s : Work b k) : Work b k :=
  p.foldl (fun s g => g.act x s) s

theorem run_append (p q : List (Gate b k)) (x : Word b) (s : Work b k) :
    run (p ++ q) x s = run q x (run p x s) := by
  simp [run, List.foldl_append]

theorem reverse_run (p : List (Gate b k)) (x : Word b) (s : Work b k) :
    run p.reverse x (run p x s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons]
    change run (p.reverse ++ [g]) x (run p x (g.act x s)) = s
    rw [run_append, ih]
    exact g.act_involutive x s

theorem neg_run (i : Fin k) (x : Word b) (s : Work b k) :
    run [.neg i] x s = (s.1, Function.update s.2.1 i (!s.2.1 i), s.2.2) := rfl

theorem hit_run (i : Fin k) (p : Ripple.Code b) (x : Word b) (s : Work b k) :
    run (p.map (Gate.hit i)) x s =
      let r := p.run (indexBits b x, s.1, s.2.1 i)
      (r.2.1, Function.update s.2.1 i r.2.2, s.2.2) := by
  induction p generalizing s with
  | nil => simp [run, Ripple.Code.run]
  | cons g p ih =>
    let r := g.act (indexBits b x, s.1, s.2.1 i)
    change run (p.map (Gate.hit i)) x (Gate.act (.hit i g) x s) =
      let q := Ripple.Code.run p r
      (q.2.1, Function.update s.2.1 i q.2.2, s.2.2)
    rw [ih]
    simp only [Gate.act, Function.update_self, Function.update_idem]
    change (let q := Ripple.Code.run p (indexBits b x, r.2)
            (q.2.1, Function.update s.2.1 i q.2.2, s.2.2)) = _
    rw [← show r.1 = indexBits b x from CutGate.unchanged g _]

private theorem merge_run (p : Ripple.Code k) (x : Word b) (s : Work b k) :
    run (p.map Gate.merge) x s =
      let r := p.run (indexBits k s.2.1, s.2.2.1, s.2.2.2)
      (s.1, s.2.1, r.2) := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    let r := g.act (indexBits k s.2.1, s.2.2.1, s.2.2.2)
    change run (p.map Gate.merge) x (Gate.act (.merge g) x s) =
      (s.1, s.2.1, (Ripple.Code.run p r).2)
    rw [ih]
    change (s.1, s.2.1, (Ripple.Code.run p (indexBits k s.2.1, r.2)).2) = _
    rw [← show r.1 = indexBits k s.2.1 from CutGate.unchanged g _]

def combine (b k : ℕ) : List (Gate b k) :=
  .out :: (Ripple.program k Ripple.nonzero).map Gate.merge

theorem combine_run (x : Word b) (f : Word k) (t : Bool) :
    run (combine b k) x (clean b k f t) = clean b k f (t ^^ decide (f = fun _ => false)) := by
  change run ((Ripple.program k Ripple.nonzero).map Gate.merge) x (clean b k f (!t)) = _
  rw [merge_run]
  change (fun _ => false, f,
    ((Ripple.program k Ripple.nonzero).run (Ripple.blank (indexBits k f) (!t))).2) = _
  rw [Ripple.nonzero_run]
  have hz : (indexBits k).symm 0 = fun _ => false := by
    funext i
    rw [indexBits_symm_testBit]
    simp
  have hf : indexBits k f = 0 ↔ f = fun _ => false := by
    rw [← (indexBits k).eq_symm_apply, hz]
  rw [Bool.decide_congr (not_congr hf)]
  by_cases h : f = (fun _ => false) <;> cases t <;> simp [clean, Ripple.blank, h]

theorem combine_length (b k : ℕ) : (combine b k).length = 2*k+2 := by
  simp [combine, Ripple.program_length]

end PathPrinting.Electrical.CutSweep
