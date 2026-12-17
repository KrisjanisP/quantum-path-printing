module

public import PathPrinting.SingleCall
public import PathPrinting.ReplyWitness

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

def chooseCode (s : Stack r L) (A : Q.Stamps) (x : V)
    (out : Option (V × V)) : Paid (Option (Code r L)) := by
  classical
  let K := Q.filterAt D.σ A (latest s)
  let J := Q.filterAt D.σ A s.length
  exact match out with
    | none => Paid.ret none
    | some (u,v) =>
      if K.Adj u v then
        Paid.seq (D.estimate (latest s) K x) fun U =>
          Paid.seq (D.estimate s.length J x) fun B =>
            D.tag (latest s) K x u v U B
      else Paid.ret none

theorem chooseCode_cap (s : Stack r L) (A : Q.Stamps) (x : V)
    (out : Option (V × V)) :
    Paid.Bound (D.chooseCode s A x out) ((2+3*L)*D.cap) := by
  classical
  cases out with
  | none => exact Paid.ret_bound _ _
  | some e =>
    rcases e with ⟨u,v⟩
    unfold chooseCode
    dsimp only
    split
    · have h := (D.estimate_cap (latest s) (Q.filterAt D.σ A (latest s)) x).seq
        (fun U => (D.estimate_cap s.length (Q.filterAt D.σ A s.length) x).seq
          (fun B => D.tag_cap (latest s) (Q.filterAt D.σ A (latest s)) x u v U B))
      convert h using 1; ring
    · exact Paid.ret_bound _ _

variable {D} {x : V}

theorem Ready.chooseCode (h : D.Ready) {s : Stack r L}
    (hx : x ∈ Q.route.support) (hi : s.length ≤ Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) {R : Answers V r L}
    (hr : R.Correct D.σ D.f D.c D.τ) :
    let A := Q.stamps D.σ x s.length
    let C := R.calls D.σ D.f
    Paid.Meets (D.chooseCode s A x (C.boundary s A x))
      (fun z => ∃ S : Answers V r L, S.Correct D.σ D.f D.c D.τ ∧
        (S.calls D.σ D.f).code s A x = z)
      (D.unit x s.length + ((3*L+1:ℕ):ℝ)*D.unit x (latest s)) (3*D.δ) := by
  classical
  dsimp only
  obtain ⟨q,hq⟩ := Answers.route_target h.sound.valid hx
  have hb := hr.boundary h.sound.valid h.sound.root hi hx hs le_rfl q hq
  have hl := (latest_le s).trans hi
  have hK := Q.filterAt_eq D.σ x (latest_le s)
  have hJ := Q.filterAt_eq D.σ x (le_rfl : s.length ≤ s.length)
  cases he : (R.calls D.σ D.f).boundary s (Q.stamps D.σ x s.length) x with
  | none =>
    apply Paid.ret_meets
    · exact ⟨R,hr,by simp [Calls.code,he]⟩
    · have := D.unit_nonneg x s.length
      have := D.unit_nonneg x (latest s)
      positivity
    · linarith [h.risk]
  | some e =>
    rcases e with ⟨u,v⟩
    have hscan : Forest.scan (outside (Q.graph D.σ x s.length)) q = some (u,v) := hb.symm.trans he
    have hext := exit_of_scan h.sound.valid.forest (G.deleteEdges_le _) q hq hscan
    by_cases hadj : (Q.graph D.σ x (latest s)).Adj u v
    · have hne : latest s ≠ s.length := by
        intro heq
        apply hext.out
        exact hext.near.trans (heq ▸ hadj.reachable)
      have hnear := hext.near.mono (Q.graph_anti D.σ x (latest_le s))
      have hfirst := h.estimate hx hl
      have hsecond := h.estimate hx hi
      have hseq := hfirst.seq (show 0 ≤ D.δ + D.δ from by linarith [h.risk]) (fun U hU =>
        hsecond.seq (le_of_lt h.risk) (fun B hB =>
          (h.tag hx hl hnear v U B).weaken
            (P' := fun z => ∃ S : Answers V r L, S.Correct D.σ D.f D.c D.τ ∧
              (S.calls D.σ D.f).code s (Q.stamps D.σ x s.length) x = z)
            (fun z hz => by
            obtain ⟨a,ha,rfl⟩ := hz
            obtain ⟨S,hS,hattempt⟩ := hr.witness hne hadj hU hB ha
            refine ⟨S,hS,?_⟩
            have hbS := hS.boundary h.sound.valid h.sound.root hi hx hs le_rfl q hq
            have hbS' : (S.calls D.σ D.f).boundary s (Q.stamps D.σ x s.length) x =
                some (u,v) := hbS.trans hscan
            rw [Calls.code, hbS']
            exact hattempt) le_rfl le_rfl))
      convert hseq using 1 <;> (try simp only [Meter.chooseCode,hK,hJ,hadj, ite_true]) <;>
        push_cast <;> ring
    · have hnone : D.chooseCode s (Q.stamps D.σ x s.length) x (some (u,v)) = Paid.ret none := by
        unfold Meter.chooseCode
        dsimp only
        rw [hK]
        simp [hadj]
      rw [hnone]
      apply Paid.ret_meets
      · refine ⟨R,hr,?_⟩
        rw [Calls.code,he]
        simp [Answers.calls,Answers.attempt,hK,hadj]
      · have := D.unit_nonneg x s.length
        have := D.unit_nonneg x (latest s)
        positivity
      · linarith [h.risk]

end PathPrinting.Forest.CutPlan.Meter
