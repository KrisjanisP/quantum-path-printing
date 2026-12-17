module

public import PathPrinting.ArborSegment
public import PathPrinting.ArborScan
public import PathPrinting.ArborVotes

@[expose] public section
namespace PathPrinting.Dialogue.Stepper
open Forest.Arbor

variable {Ω V : Type} {q : Menu Ω} (d : Decoder q)
  (addr : V → V → q.Index) (cast : ∀ v w, q.Answer (addr v w) → Option (V × V))

/-- Store just the number of successes and the current walk vertex.
A failed reading preserves the number of successes and clears the vertex. -/
def walkCount (y : V) (M : ℕ) (x : V) :
    Stepper d.menu (ℕ × ℕ) (Fin (M+1) × Option V) :=
  ⟨(0,some x), fun (j,v) =>
    if h : j.val < M then
      match v with
      | none => .halt (j.val,j.val+1)
      | some u => .ask (addr u y) fun a =>
        match cast u y (d.cast (addr u y) a) with
        | none => (j,none)
        | some (_,w) => (⟨j.val+1,Nat.succ_lt_succ h⟩,some w)
    else .halt (M,M)⟩

private theorem walkCount_post (t : Dialogue q (ℕ × ℕ)) (j : ℕ) :
    (d.project (t.post (fun a => (a.1+1,a.2+1)))).post (fun a => (j+a.1,j+a.2)) =
      (d.project t).post (fun a => (j+1+a.1,j+1+a.2)) := by
  simp only [Dialogue.post,Decoder.project_bind,bind_join,Dialogue.bind,Decoder.project]
  apply congrArg ((d.project t).bind)
  funext a
  rw [show j+(a.1+1) = j+1+a.1 by omega, show j+(a.2+1) = j+1+a.2 by omega]

theorem walkCount_realizes (y : V) (M : ℕ) (x : V) :
    (walkCount d addr cast y M x).Realizes
      (d.project (count (fun v w => .ask (addr v w) (fun a => .stop (cast v w a))) y M x)) := by
  let read (v w : V) : Dialogue q (Option (V × V)) :=
    .ask (addr v w) (fun a => .stop (cast v w a))
  let p := walkCount d addr cast y M x
  have go (k : ℕ) (j : Fin (M+1)) (h : j.val+k = M) (v : V) :
      Tracks p.step (j,some v)
        ((d.project (count read y k v)).post (fun a => (j.val+a.1,j.val+a.2))) := by
    induction k generalizing j v with
    | zero =>
      have hj : j.val = M := by omega
      change Tracks p.step _ (.stop (j.val+0,j.val+0))
      exact .halt (by
        simp only [p,walkCount,dite_eq_right (show ¬ j.val < M by omega)]
        simp only [hj,Nat.add_zero])
    | succ k ih =>
      have hj : j.val < M := by omega
      let j' : Fin (M+1) := ⟨j.val+1,Nat.succ_lt_succ hj⟩
      let next (a : d.menu.Answer (addr v y)) : Fin (M+1) × Option V :=
        match cast v y (d.cast (addr v y) a) with
        | none => (j,none)
        | some (_,w) => (j',some w)
      change Tracks p.step _ (.ask (addr v y) (fun a =>
        Dialogue.post (d.project (match cast v y (d.cast (addr v y) a) with
          | none => .stop (0,1)
          | some (_,w) => (count read y k w).post (fun z => (z.1+1,z.2+1))))
          (fun z => (j.val+z.1,j.val+z.2))))
      refine .ask (next := next) (by simp only [p,walkCount,dite_eq_left hj,next,j']) ?_
      intro a
      cases ha : cast v y (d.cast (addr v y) a) with
      | none =>
        simp only [ha,next,Decoder.project,Dialogue.post,Dialogue.bind,Nat.add_zero]
        exact .halt (by simp only [p,walkCount,dite_eq_left hj])
      | some s =>
        obtain ⟨u,w⟩ := s
        simp only [ha,next,walkCount_post]
        exact ih j' (by dsimp only [j']; omega) w
  have hz (t : Dialogue d.menu (ℕ × ℕ)) : t.post (fun a => (0+a.1,0+a.2)) = t := by
    induction t with
    | stop a => cases a; simp only [Dialogue.post,Dialogue.bind,Nat.zero_add]
    | ask i _ ih => exact congrArg (Dialogue.ask i) (funext ih)
  change Tracks p.step (0,some x) (d.project (count read y M x))
  rw [← hz (d.project (count read y M x))]
  exact go M 0 (Nat.zero_add _) x

end PathPrinting.Dialogue.Stepper
