module

public import PathPrinting.Spine
public import PathPrinting.Lineage
public import PathPrinting.Archive
public import PathPrinting.ReplayStack

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {rows : List (Row V r L)}

theorem Calls.Spine.held {z : V} {s : Stack r L}
    (hs : (R.calls σ f).Spine σ rows z s) (h : Journal σ rows)
    (hR : R.Correct σ f c τ) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ) :
    Held σ f c τ z s := by
  induction hs with
  | nil => exact held_nil
  | @cons u z t n _ mem near _ _ ih =>
    refine ih.push n _ ?_ near
    intro a ha
    obtain ⟨hi,hu⟩ := h.inside _ mem
    have hd := hR.record hQ hr hc ht hi hu ih
    change (R.calls σ f).code t (Q.stamps σ u t.length) u = some a at ha
    dsimp only at hd
    rw [ha] at hd
    exact ⟨_,hd⟩

namespace Journal

variable (h : Journal σ rows)

/-- Every direction search used for descent is recorded at its own
entry pin. At a terminal leaf the table gives a proof-only completion:
no decision is executed there, no frame is pushed, and no descendant
can charge this tag. -/
theorem archive (hR : R.Correct σ f c τ) (hQ : Q.Valid) (hr : Q.rootOK σ)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (hist : (R.calls σ f).Recorded σ rows)
    {par : Fin rows.length → Option (Fin rows.length)}
    (hl : h.entries.Lineage (fun i => (rows.get i).1)
      (fun i => (R.calls σ f).choiceAt σ (rows.get i)) par) :
    ∃ (p : Fin rows.length → Option (Fin rows.length)) (D : h.entries.Archive c p f τ),
      D.par = par ∧ (∀ i, D.tag i = (R.calls σ f).choiceAt σ (rows.get i)) ∧
      ∀ i v, p i = some v → (h.entries.level v).val = latest (rows.get i).1 := by
  let C := R.calls σ f
  let edge (a : Row V r L) :=
    (C.boundary a.1 (Q.stamps σ a.2 a.1.length) a.2).getD (a.2,a.2)
  obtain ⟨p,links,zero,depth⟩ := hl.pointers
  refine ⟨p,⟨par,fun i => C.choiceAt σ (rows.get i),fun i => edge (rows.get i),
    links,?_,?_⟩,rfl,fun _ => rfl,depth⟩
  · intro i hi
    have he := (zero i).mp hi
    rw [hl.depth,Calls.choiceAt,he]
    exact ⟨rfl,rfl⟩
  · intro i v hp
    have ha := (links.ancestor hp).1.2
    have hg : h.entries.net v = Q.graph σ (rows.get i).2 (latest (rows.get i).1) := by
      unfold Entries.net
      rw [Q.graph_eq σ _ ha,depth i v hp]
      rfl
    rw [hg]
    have hi := List.get_mem rows i
    obtain ⟨hlen,hpin⟩ := h.inside _ hi
    exact hR.record hQ hr hc ht hlen hpin ((hist _ hi).held h hR hQ hr hc ht)

end Journal
end PathPrinting.Forest.CutPlan
