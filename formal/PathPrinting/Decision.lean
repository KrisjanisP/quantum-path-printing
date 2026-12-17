module

public import PathPrinting.Checkpoint
public import PathPrinting.MeasuredCode

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G K J : SimpleGraph V} {r L : ℕ}
  (f : V ↪ Bits r) (c : V → ℕ) (τ : Fin L → Seed r)

/-- This is the proof record of one nonroot decision. No code is
requested without an exit retained by the strict checkpoint. The two
outcomes of an attempted search have different certificates. -/
def Decision (G K J : SimpleGraph V) (x t : V) (e : V × V) :
    Option (Code r L) → Prop
  | none => ExitPair G J x t e ∧ Omitted f c τ K J x e
  | some a => ExitAt G J x t e.1 e.2 ∧
      ∃ (j : Fin (r+1)) (U D : ℕ),
        (region f c K x e.1 e.2).Certified τ j (∑ z ∈ zone J x, c z) U D a

theorem bypass_tag {x t : V} (q : G.Walk x t) (hq : q.IsPath) (K J : SimpleGraph V)
    (hn : ∀ u v, scan (outside J) q = some (u,v) → ¬ K.Adj u v) :
    Decision f c τ G K J x t ((scan (outside J) q).getD (x,x)) none := by
  refine ⟨⟨q,hq,rfl⟩,Or.inl ?_⟩
  cases he : scan (outside J) q with
  | none => exact K.loopless.irrefl _
  | some e => exact hn e.1 e.2 he

namespace Search
variable (A : Search K)

/-- The measured encoding certificate also provides the actual replies
needed for accounting on the `none` branch. -/
theorem record (hG : G.IsAcyclic) (hK : K ≤ G) (hJ : J ≤ K)
    {t u v : V} (q : G.Walk A.root t) (hq : q.IsPath)
    (he : scan (outside J) q = some (u,v)) (U D n : ℕ)
    (hU : (∑ z ∈ zone K A.root, A.c z) ≤ U)
    (hu : U ≤ 1024*(∑ z ∈ zone K A.root, A.c z))
    (hD : (∑ z ∈ zone J A.root, A.c z) ≤ D)
    (hd : D ≤ 1024*(∑ z ∈ zone J A.root, A.c z))
    (e : A.Reports (TagId r L) r) (h : A.Encodes f u v τ J U D n e) :
    Decision f A.c τ G K J A.root t (u,v)
      (encode (widthExp r (64*U)) U D (A.replies e)) := by
  have hx := exit_of_scan hG (hJ.trans hK) q hq he
  cases ha : encode (widthExp r (64*U)) U D (A.replies e) with
  | none =>
    exact ⟨⟨q,hq,by rw [he]; rfl⟩,.inr ⟨U,D,A.replies e,hU,hu,hD,hd,
      A.replies_correct f u v (hx.near.mono hJ) τ _ n e h.1,ha⟩⟩
  | some a =>
    refine ⟨hx,widthExp r (64*U),U,D,?_⟩
    have hc := h.2
    simpa only [ha] using hc

end Search
end PathPrinting.Forest
