module

public import PathPrinting.TreeFinish
public import PathPrinting.TreeRates
public import PathPrinting.TreePrices

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Paid
variable {V : Type} [Fintype V] [DecidableEq V] {D G : SimpleGraph V} {J L K H : ℕ}

theorem front_runs (C : Dial V) (hd : D ≤ G) (hj : BinaryHeight J) (hl : BinaryHeight L)
    (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) (n : ℕ) (x y : V) :
    let p := front C.P C.c J L C.i G D key d decode n x y
    Builds (Shot G C.c) p ∧ Bound p (frontFee d n*C.stride) := by
  obtain ⟨hc,hb⟩ := voltageStep_runs C hd hl key d decode n x y
  dsimp only [front,ask]
  rw [frontFee,add_mul,one_mul]
  constructor
  · apply ((C.shared_code hd hj x y).send _).seq
    rintro (_|_)
    · exact Builds.ret _ _
    · exact hc.send _
  · apply ((C.shared_bound D J x y).send _).seq
    rintro (_|_)
    · exact ret_bound _ _
    · exact hb.send _

theorem side_runs (C : Dial V) (hd : D ≤ G) (hl : BinaryHeight L)
    (hk : BinaryHeight K) (hh : BinaryHeight H)
    (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) (n w : ℕ) (x y z : V) :
    let p := outward (poll C.P C.c L K H C.i G D key d decode n x y) (w+1) z
    Builds (Shot G C.c) p ∧ Bound p (sideFee d n w*C.stride) := by
  have hp (a : V) := poll_runs C hd (hl.scale 7) hk key d decode n x y a
    (advance_runs C hd hh key d decode n x y a)
  dsimp only
  rw [sideFee,mul_assoc]
  exact ⟨outward_builds (fun a => (hp a).1) _ _,outward_bound (fun a => (hp a).2) _ _⟩

theorem finish_runs (C : Dial V) (hd : D ≤ G) (hl : BinaryHeight L)
    (hk : BinaryHeight K) (hh : BinaryHeight H)
    (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) (n w : ℕ) (x y : V) (e : V × V) :
    let p := finish C.P C.c L K H C.i G D key d decode n w x y e
    Builds (Shot G C.c) p ∧ Bound p (2*sideFee d n w*C.stride) := by
  obtain ⟨hc,hb⟩ := side_runs C hd hl hk hh key d decode n w x y e.1
  obtain ⟨hc',hb'⟩ := side_runs C hd hl hk hh key d decode n w y x e.2
  dsimp only [finish]
  rw [two_mul,add_mul]
  constructor
  · apply hc.seq
    rintro (_|a)
    · exact Builds.ret _ _
    · exact hc'.send _
  · apply hb.seq
    rintro (_|a)
    · exact ret_bound _ _
    · exact hb'.send _

end PathPrinting.Blocks.Kruskal
