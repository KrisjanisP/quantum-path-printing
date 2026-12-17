module

public import PathPrinting.ArborStepper
public import PathPrinting.ArborVotes

@[expose] public section
namespace PathPrinting.Dialogue.Stepper

variable {Ω S : Type} {q : Menu Ω}

def voteClamp (n j : ℕ) : Fin (n+1) :=
  ⟨min j n,Nat.lt_succ_of_le (Nat.min_le_right j n)⟩

def voteRestart (p : Stepper q Bool S) (n k : ℕ) (a : Fin (n+1)) :
    Instruction q (Fin (n+1)) (Fin (n+1) × Fin (n+1) × S) :=
  match k with
  | 0 => .halt a
  | k+1 => match p.step p.start with
    | .halt b => .halt (voteClamp n (a.val+(if b then k+1 else 0)))
    | .ask i next => .ask i (fun x => (voteClamp n (k+1),a,next x))

/-- Count `n` copies of a Boolean body. Finishing a copy starts the next
copy's first query in the same step. If the body halts at its start, the
remaining votes are constant and can be added together. -/
def votes (p : Stepper q Bool S) (n : ℕ) :
    Stepper q (Fin (n+1)) (Fin (n+1) × Fin (n+1) × S) :=
  ⟨(voteClamp n n,0,p.start),fun (remaining,a,s) =>
    match remaining.val with
    | 0 => .halt a
    | k+1 => match p.step s with
      | .halt b => voteRestart p n k (voteClamp n (a.val+b.toNat))
      | .ask i next => .ask i (fun x => (remaining,a,next x))⟩

private theorem vote_step_succ (p : Stepper q Bool S) {n k : ℕ}
    (a : Fin (n+1)) (s : S) (hk : k+1 ≤ n) :
    (p.votes n).step (voteClamp n (k+1),a,s) =
      match p.step s with
      | .halt b => voteRestart p n k (voteClamp n (a.val+b.toNat))
      | .ask i next => .ask i (fun x => (voteClamp n (k+1),a,next x)) := by
  simp only [votes,voteClamp,Nat.min_eq_left hk]

private theorem vote_clamp_bump {n k : ℕ} (a : Fin (n+1))
    (ha : a.val+(k+1) ≤ n) (b : Bool) :
    voteClamp n (a.val+b.toNat) = Recipe.bump a ha b :=
  Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ (Recipe.bump a ha b).isLt))

private theorem vote_constant (n k : ℕ) (a : Fin (n+1)) (ha : a.val+k ≤ n) (b : Bool) :
    Dialogue.votes.go (.stop b : Dialogue q Bool) n k a ha =
      .stop (voteClamp n (a.val+(if b then k else 0))) := by
  induction k generalizing a with
  | zero =>
    rw [Dialogue.votes.go]
    exact congrArg Dialogue.stop (Fin.ext (by
      simp [voteClamp,Nat.min_eq_left (Nat.le_of_lt_succ a.isLt)]))
  | succ k ih =>
    rw [Dialogue.votes.go]
    change Dialogue.votes.go (.stop b) n k (Recipe.bump a ha b) _ = _
    rw [ih]
    apply congrArg (fun j => Dialogue.stop (voteClamp n j))
    cases b
    · simp [Recipe.bump]
    · simp [Recipe.bump]
      omega

private theorem vote_tracks {p : Stepper q Bool S} {t : Dialogue q Bool}
    (ht : p.Realizes t) (n k : ℕ) (a : Fin (n+1)) (ha : a.val+(k+1) ≤ n)
    {s : S} {v : Dialogue q Bool} (h : Tracks p.step s v) :
    Tracks (p.votes n).step (voteClamp n (k+1),a,s)
      (v.bind fun b => Dialogue.votes.go t n k (Recipe.bump a ha b)
        (Recipe.bump_room a ha b)) := by
  induction k using Nat.strong_induction_on generalizing a s v with
  | ind k smaller =>
    have hk : k+1 ≤ n := by omega
    induction h with
    | @ask s i cont next hs _ ih =>
      refine .ask (next := fun x => (voteClamp n (k+1),a,next x)) ?_ ih
      simp only [vote_step_succ p a s hk,hs]
    | @halt s b hs =>
      have he : (p.votes n).step (voteClamp n (k+1),a,s) =
          voteRestart p n k (Recipe.bump a ha b) := by
        simp only [vote_step_succ p a s hk,hs,vote_clamp_bump a ha b]
      change Tracks (p.votes n).step _ (Dialogue.votes.go t n k
        (Recipe.bump a ha b) (Recipe.bump_room a ha b))
      cases k with
      | zero => exact .halt he
      | succ k =>
        change Tracks p.step p.start t at ht
        cases ht with
        | halt hstart =>
          rw [vote_constant]
          exact .halt (he.trans (by simp only [voteRestart,hstart]))
        | @ask _ i cont next hstart hnext =>
          rw [Dialogue.votes.go]
          refine .ask (next := fun x => (voteClamp n (k+1),Recipe.bump a ha b,next x))
            (he.trans (by simp only [voteRestart,hstart])) ?_
          intro x
          exact smaller k (Nat.lt_succ_self k) _ (Recipe.bump_room a ha b) (hnext x)

theorem Realizes.votes {p : Stepper q Bool S} {t : Dialogue q Bool}
    (h : p.Realizes t) (n : ℕ) : (p.votes n).Realizes (t.votes n) := by
  cases n with
  | zero => exact .halt rfl
  | succ k => exact vote_tracks h (k+1) k 0 (by simp) h

end PathPrinting.Dialogue.Stepper
