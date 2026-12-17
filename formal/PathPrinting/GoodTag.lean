module

public import PathPrinting.CallTable

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction

variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {x : V}

theorem Correct.decision (h : R.Correct σ f c τ) (hQ : Q.Valid)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (s : Stack r L) (hi : s.length ≤ Q.m) (hx : x ∈ Q.route.support)
    (q : G.Walk x Q.target) (hq : q.IsPath) :
    let J := Q.graph σ x s.length
    let K := Q.graph σ x (latest s)
    let out := Forest.scan (outside J) q
    Decision f c τ G K J x Q.target (out.getD (x,x))
      (out.bind (R.attempt σ s (Q.stamps σ x s.length) x)) := by
  classical
  dsimp only
  have hl : latest s ≤ Q.m := (latest_le s).trans hi
  have hJK : Q.graph σ x s.length ≤ Q.graph σ x (latest s) :=
    Q.graph_anti σ x (latest_le s)
  cases he : Forest.scan (outside (Q.graph σ x s.length)) q with
  | none =>
    simpa [he] using bypass_tag f c τ q hq (Q.graph σ x (latest s))
      (Q.graph σ x s.length) (by intro u v huv; simp [he] at huv)
  | some e =>
    rcases e with ⟨u, v⟩
    have hex := exit_of_scan hQ.forest (G.deleteEdges_le _) q hq he
    have hnear := hex.near.mono hJK
    have hU := h.mass s.length (latest s) hl x hx
    have hD := h.mass s.length s.length hi x hx
    have hr := h.replies s.length (latest s) hl x hx u v hnear
    simp only [Option.getD_some, Option.bind_some]
    unfold attempt
    rw [Q.filterAt_eq σ x (latest_le s), Q.filterAt_eq σ x le_rfl]
    dsimp only
    split
    · rename_i hadj
      have hreplies := fun b => hr hadj
        (widthExp r (64 * R.estimate s.length (latest s) (Q.graph σ x (latest s)) x)) b
      have henc := graph_encode f c (Q.graph σ x (latest s)) x u v τ
        (ht (latest s) hl x u v) (Q.graph σ x s.length) hJK hc
        (R.estimate s.length (latest s) (Q.graph σ x (latest s)) x)
        (R.estimate s.length s.length (Q.graph σ x s.length) x)
        hU.1 hU.2 hD.1 hD.2 _ hreplies
      cases ha : encode (widthExp r (64 * R.estimate s.length (latest s)
          (Q.graph σ x (latest s)) x))
          (R.estimate s.length (latest s) (Q.graph σ x (latest s)) x)
          (R.estimate s.length s.length (Q.graph σ x s.length) x)
          (R.table s.length (latest s) (Q.graph σ x (latest s)) x u v _) with
      | none =>
        exact ⟨⟨q, hq, by simp [he]⟩, Or.inr ⟨_, _, _, hU.1, hU.2, hD.1, hD.2,
          hreplies, ha⟩⟩
      | some a =>
        exact ⟨hex, _, _, _, by simpa only [ha] using henc⟩
    · rename_i hadj
      exact ⟨⟨q, hq, by simp [he]⟩, Or.inl hadj⟩

end PathPrinting.Forest.CutPlan.Answers
