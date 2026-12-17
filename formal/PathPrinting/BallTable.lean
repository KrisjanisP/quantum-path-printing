module

public import PathPrinting.BallTree
public import PathPrinting.BallLevels

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Paid

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {b A R n : ℕ} {η δ : ℝ} {X Y : Finset V} {I : Span p.length}
  {ask : Node V} {f : Span p.length → ℝ}

/-- Two recursive calls per split, irrespective of how many cells the
parent grid needs. Empty grids signal exhaustion or a malformed split. -/
def build (ask : Node V) : ℕ → Finset V → Finset V → Paid (Grid V)
  | 0, _, _ => ret []
  | n+1, X, Y => (ask X Y).seq fun a =>
      match a with
      | .inl g => ret g
      | .inr Z =>
        if hz : Z.Nonempty then
          (build ask n X Z).seq fun l =>
            (build ask n Z Y).send fun r => tabulate X Y (joinCell Z hz l r)
        else ret []

def tableRisk {d : ℕ} (I : Span d) (δ : ℝ) := (2*I.len-1 : ℝ)*δ

theorem tableRisk_nonneg {d : ℕ} (I : Span d) (h : 0 ≤ δ) : 0 ≤ tableRisk I δ := by
  have hl : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
  exact mul_nonneg (by linarith) h

/-- A table returns exact distances and a valid hint for each pair.
The invoice packs into n disjoint-interval levels. The failure bound
charges at most 2ℓ-1 node calls, including the leaves. -/
theorem Reliable.table (h : Reliable ask p b A R η f δ)
    (hx : Boundary p b A I.left X) (hy : Boundary p b A I.right Y)
    (hf : Enough η I n) :
    Ensures (build ask n X Y) (fun g t => ExactGrid p b η I X Y g ∧ Layers f I n t)
      (tableRisk I δ) := by
  induction n generalizing I X Y with
  | zero => exact (hf.ne_zero rfl).elim
  | succ n ih =>
    have hlen : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
    have hrem : 0 ≤ tableRisk I δ - δ := by
      unfold tableRisk
      nlinarith [h.risk]
    have hnode : Ensures (ask X Y)
        (fun a t => GoodReply p b A R η I X Y a ∧ t ≤ f I) δ := h.localLaw I X Y hx hy
    rw [build,show tableRisk I δ = δ + (tableRisk I δ - δ) by ring]
    apply hnode.seq hrem
    rintro (g|Z) t ⟨hg,ht⟩
    · apply ensures_ret _ hrem
      refine ⟨exact_local hg,?_⟩
      simpa only [Nat.add_comm 1 n] using (Layers.one ht).stack (Layers.zero f I n)
    · change Divider p b A I.left I.right η Z at hg
      simp only [dite_eq_left hg.nonempty]
      obtain ⟨k,hs,hz⟩ := hg.split
      obtain ⟨hfl,hfr⟩ := hs.children h.shrink hf
      have hsum : (hs.first.len:ℝ)+hs.last.len = I.len := by exact_mod_cast hs.sum
      have he : tableRisk I δ - δ = tableRisk hs.first δ + tableRisk hs.last δ := by
        unfold tableRisk
        rw [← hsum]
        ring
      rw [he]
      apply (ih (I := hs.first) hx hz hfl).seq (tableRisk_nonneg hs.last h.risk)
      rintro l u ⟨hl,hu⟩
      apply (ih (I := hs.last) hz hy hfr).send
      rintro r v ⟨hr,hv⟩
      refine ⟨exact_join hx hy hg hs hz hl hr,?_⟩
      have hpair : Layers f I n (u+v) := hu.siblings hv rfl rfl rfl
      simpa only [Nat.add_comm 1 n] using (Layers.one ht).stack hpair

end PathPrinting.Balls
