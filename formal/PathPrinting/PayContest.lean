module

public import PathPrinting.PayRow
public import PathPrinting.ContestOnline

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Paid

variable {V : Type} [Fintype V] {G D : SimpleGraph V} (C : Dial V) (hd : D ≤ G)

theorem qualify_with {Q : Pricing} {L : ℕ} (ht : C.Tickets Q D L)
    (x y : V) (q : ℕ) (hq : 4+q ≤ L) (R : Rules) (e : Option D.edgeSet) :
    Builds Q (C.qualify D x y (2^q) R e) := by
  have hh : HeightAt (2^q) q := ⟨q,rfl,le_rfl⟩
  have h0 := hh.mono (show q ≤ L by omega)
  have h2 := (hh.scale (k := 2)).mono (show 2+q ≤ L by omega)
  have h4 := (hh.scale (k := 4)).mono hq
  cases e with
  | none => exact Builds.ret _ _
  | some e =>
    have ht' := ht.deleted e
    simp only [qualify]
    apply Builds.seq
    · unfold orient
      apply (C.shared_with ht' h2 _ _).seq
      intro a
      split
      · exact (C.ratio_with ht' h0 _ _).1.send _
      · unfold compareEnds
        exact (C.coord_with ht' h4 _ _ _).1.seq fun _ =>
          (C.coord_with ht' h4 _ _ _).1.send _
    · intro z
      unfold screenEnd screening
      exact ((C.shared_with ht.base h0 _ _).seq fun _ =>
        (C.shared_with ht.base h0 _ _).send _).send _

include hd

theorem qualify_code (x y : V) (q : ℕ) (R : Rules) (e : Option D.edgeSet) :
    Builds (Shot G C.c) (C.qualify D x y (2^q) R e) :=
  C.qualify_with (C.tickets hd (4+q)) x y q le_rfl R e

theorem score_code (x y : V) (q : ℕ) (e : Option D.edgeSet) :
    Builds (Shot G C.c) (C.examineScore D x y (2^q) e) := by
  cases e with
  | none => exact Builds.ret _ _
  | some e => exact C.shared_code ((D.deleteEdges_le _).trans hd) ⟨q,rfl⟩ _ _

theorem entry_code (hp : 0 < C.P.shots) {k : ℕ} (hk : 0 < k)
    (x y : V) (R : Rules) (b : Batch) (w : ℝ) :
    Subsidy (Shot G C.c) k C.stride (C.newEntry D x y R b w) := by
  unfold newEntry atCut
  have hdraw := Subsidy.draw (C.edge_takes hd hp b.K x y) k b.drawPrice
  have hs : Subsidy (Shot G C.c) k C.stride
      (Paid.seq ((bandEdges C.P C.c (2^b.K) C.i D x y).map
        (fun z => (z,b.drawPrice))) fun d =>
          (C.examineScore D x y (2^b.K) d).send fun a =>
            if a ≤ w+2*(5*C.P.θ) then d else none) := by
    simpa only [Nat.add_zero, ticket] using
      hdraw.seq (fun d => (Subsidy.paid (C.score_code hd x y b.K d) hk).send _)
  simpa only [Nat.add_zero] using
    (hs.seq fun d => Subsidy.paid (C.qualify_code hd x y b.K R d) hk).send _

end PathPrinting.Electrical.Dial
