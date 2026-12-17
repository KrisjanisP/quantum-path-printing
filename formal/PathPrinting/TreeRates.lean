module

public import PathPrinting.TreePoll

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Paid

variable {V : Type} [Fintype V] [DecidableEq V] {D G : SimpleGraph V} {H L K : ℕ}

theorem poll_runs (C : Dial V) (hd : D ≤ G) (hl : BinaryHeight (128*L))
    (hk : BinaryHeight K) (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V)
    (n : ℕ) (x y z : V)
    (ha : let p := advance C.P C.c H C.i D key d decode n x y z
          Builds (Shot G C.c) p ∧ Bound p (fee d n*C.stride)) :
    let p := poll C.P C.c L K H C.i G D key d decode n x y z
    Builds (Shot G C.c) p ∧ Bound p ((2+fee d n)*C.stride) := by
  dsimp only at ha ⊢
  have read_runs (E : SimpleGraph V) (he : E ≤ G) {j : ℕ} (hj : BinaryHeight j) :
      Builds (Shot G C.c) (ask C.P C.c j C.i E x y) ∧
        Bound (ask C.P C.c j C.i E x y) C.stride := by
    unfold ask
    exact ⟨(C.shared_code he hj x y).send _, (C.shared_bound E j x y).send _⟩
  have bill : (2+fee d n)*C.stride = C.stride+(C.stride+fee d n*C.stride) := by
    rw [Nat.add_mul,two_mul,Nat.add_assoc]
  rw [bill]
  unfold poll
  split
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  · have hg := read_runs (puncture G z) (G.deleteEdges_le _) hl
    have hd' := read_runs (puncture D z) ((D.deleteEdges_le _).trans hd) hk
    constructor
    · apply hg.1.seq
      intro a
      cases a with
      | false => exact Builds.ret _ _
      | true =>
        simp only [↓reduceIte]
        apply hd'.1.seq
        intro b
        cases b with
        | false => exact Builds.ret _ _
        | true => exact ha.1.send _
    · apply hg.2.seq
      intro a
      cases a with
      | false => exact ret_bound _ _
      | true =>
        simp only [↓reduceIte]
        apply hd'.2.seq
        intro b
        cases b with
        | false => exact ret_bound _ _
        | true => exact ha.2.send _

omit [Fintype V] [DecidableEq V] in
theorem outward_builds {Q : Pricing} {f : V → Paid (Reply V)}
    (h : ∀ z, Builds Q (f z)) (n : ℕ) (x : V) : Builds Q (outward f n x) := by
  induction n generalizing x with
  | zero => exact Builds.ret _ _
  | succ n ih =>
    rw [outward]
    apply (h x).seq
    rintro (_|_|m)
    · exact Builds.ret _ _
    · exact Builds.ret _ _
    · exact ih m

end PathPrinting.Blocks.Kruskal
