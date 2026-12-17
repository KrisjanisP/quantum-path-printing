module

public import PathPrinting.OffsetReader
public import PathPrinting.SharedRoot

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Slots Forest Schedule
open scoped GraphFlow

def Shows {V X : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ}
    (P : Ports G p) (D : SimpleGraph V) (q : ℕ) (x y : V) (neg : Bool) (J a : ℕ)
    (post : Post D p X) (null : X) (μ : PMF X) :=
  let L := PairLaw D p q x y neg a
  (∑ j, ‖L.state J j‖^2) = 1 ∧
    Born (L.state J) (onBlank (zeroAncillas _ _) (expected P D post) null) μ

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : ℕ}

theorem probe_law (P : Ports G p) (D : SimpleGraph V) (q : ℕ) (x y : V)
    (C : Balls.Settings) (i : Index C.clocks) :
    Shows P D q x y i.2 (tick i.1) C.bits (fun _ => true) false
      (C.coin D (fun _ => 2^p) x y (2^q) i).toPMF := by
  have h := WalkReadout.pair_law (tick i.1) D x y (fun _ => 2^p) (2^q)
    (probeSign i.2) C.bits (probeSign_eq _)
    ((Balls.pair D (fun _ => 2^p) x y (2^q)).probeP_mem _ _ _ i)
  exact ⟨h.1,h.2.1⟩

theorem edge_law (P : Ports G p) (D : SimpleGraph V) (q : ℕ) (x y : V)
    (C : Balls.Settings) (i : Fin (C.clocks+1)) :
    Shows P D q x y true (tick i) C.bits (fun o => o.map Prod.fst) none
      (bandEdges C (fun _ => 2^p) (2^q) i D x y) := by
  let L := PairLaw D p q x y true C.bits
  let J := tick i
  have hv : (∑ j, ‖L.state J j‖^2) = 1 :=
    Layout.fullState_two L.layout (precisionBits J C.bits) (precisionStages J C.bits)
      L.h (1-1/J) (-1) (Or.inr rfl)
  have hw : ‖L.state J (zeroAncillas _ _)‖ ≤ 1 :=
    L.layout.minus_bound J C.bits (tick_ge _) L.h
  have htag : (expected P D (fun o => o.map Prod.fst) : L.Slot → Option D.edgeSet) =
      edgeTag _ _ _ := by
    funext j
    simp only [expected]
    cases edgeTag _ _ _ j <;> rfl
  refine ⟨hv,?_⟩
  change Born (L.state J) (onBlank (zeroAncillas _ _) (expected P D _) none) _
  rw [htag]
  exact Born.draw _ _ hv _ hw

theorem sample_law (P : Ports G p) {D : SimpleGraph V} (hd : D ≤ G) (q : ℕ)
    (x y : V) (C : Dial V) (hc : C.c = fun _ => 2^p) :
    Shows P D q x y true (tick C.i) C.P.bits id none ((Socket.ports P).feed D C x y (2^q)) := by
  rcases C with ⟨C,c,i,K,g⟩
  change c = (fun _ => 2^p) at hc
  subst c
  let C' : Dial V := ⟨C,fun _ => 2^p,i,K,g⟩
  let S := Socket.ports P
  have h := S.realizes hd C' x y (2^q) (read := expected P D id)
    (fun j => (S.receive_eq hd j).symm)
  exact ⟨h.1,h.2.1⟩

end PathPrinting.Electrical.Beam
