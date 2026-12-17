module

public import PathPrinting.TreeFront
public import PathPrinting.TreeBracket

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {key : Sym2 V → ℕ} {x y : V}
    {L K H M R n d w : ℕ} {A : ℝ} {e : V × V} {f : V → ℝ}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)} {decode : ℕ → V × V}

/-- The output pair lies in one actual block. The quantification
over shortest walks lets the proof use a fixed reference path. -/
structure Balanced (G : SimpleGraph V) (x y : V) (w : ℕ) (ab : V × V) : Prop where
  block : ∃ S, Block (core G x y) S ∧ ab.1 ∈ S ∧ ab.2 ∈ S
  order : ∀ p : G.Walk x y, p.length = G.dist x y →
    ∃ r u, r < u ∧ u ≤ p.length ∧ p.getVert r = ab.1 ∧ p.getVert u = ab.2 ∧
      (r:ℝ) ≤ (1-(7/20)/(w+1:ℝ))*p.length ∧
      ((p.length-u:ℕ):ℝ) ≤ (1-(7/20)/(w+1:ℝ))*p.length

theorem balanced {S : Set V} {a b : V} {Q : G.Walk x y} {j k l : ℕ}
    (hw : Bounded (core G x y) w) (hf : Potential G x y f)
    (hs : Block (core G x y) S) (ha : a ∈ S) (hb : b ∈ S)
    (hj : Q.getVert j = a) (hl : Q.getVert l = b) (h : Crossing Q f L j k l) :
    Balanced G x y w (a,b) := by
  refine ⟨⟨S,hs,ha,hb⟩,fun p hp => ?_⟩
  have hx : OnRoute G x y x := ⟨Q,h.simple,Q.start_mem_support⟩
  have hy : OnRoute G x y y := ⟨Q,h.simple,Q.end_mem_support⟩
  simpa only [hj,hl] using hw.crossing le_rfl hx hy le_rfl h hf hp

def CoversEdge (G D : SimpleGraph V) (x y : V) (L K : ℕ) (e : V × V) : Prop :=
  ∀ S, Block (core G x y) S → e.1 ∈ S → e.2 ∈ S → Covered G D x y S L K

variable [DecidableEq V]

def finish (P : Settings) (c : V → ℕ) (L K H : ℕ) (i : Fin (P.clocks+1))
    (G D : SimpleGraph V) (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V)
    (n w : ℕ) (x y : V) (e : V × V) : Paid (Option (V × V)) :=
  (outward (poll P c L K H i G D key d decode n x y) (w+1) e.1).seq fun
    | none => ret none
    | some a => (outward (poll P c L K H i G D key d decode n y x) (w+1) e.2).send
        (Option.map (Prod.mk a))

theorem finish_meets (h : Tuned G x y c M P i A) (hw : Bounded (core G x y) w)
    (hf : Potential G x y f) (hne : x ≠ y) (hd : D ≤ G) (hc : Fits D key d decode)
    (hr : Limits G D x y key L ((w+1)*(2*K)) R H n)
    (hm : Room L K R H M) (he : 5*P.θ < 1/24) (hj : Selected (tree D key) x y f L e) :
    Meets (finish P c L K H i G D key d decode n w x y e)
      (Trial (CoversEdge G D x y L K e) (Balanced G x y w))
      (2*sideFee d n w*A) (2*sideFee d n w*P.η) := by
  have ht := (tree_le D key).trans hd
  obtain ⟨p,hp,hl,hj⟩ := hj
  obtain ⟨hedge,hu,hv⟩ := hj.members hp ht
  obtain ⟨S,hs,hus,hvs⟩ := edge_block hedge
  have cov (h : CoversEdge G D x y L K e) := h S hs hus hvs
  have hx : Near G x x L := ⟨.nil,by simp⟩
  have hy : Near G x y L := ⟨p.mapLe ht,by rwa [Walk.length_mapLe]⟩
  have hrw : Bounded (core G y x) w := by rwa [core_reverse]
  have hrs : Block (core G y x) S := by rwa [core_reverse]
  have ha := h.nonneg
  have hη := h.precision.risk
  rw [finish,two_mul,add_mul,add_mul]
  apply (side_meets h hw hd hc hr hm he hx hp hl hne hs cov hus hu).seq (by positivity)
  rintro (_|a) h₁
  · exact ret_meets h₁ (by positivity) (by positivity)
  · apply (side_meets h hrw hd hc hr.flip hm he hy hp.reverse (by rwa [Walk.length_reverse])
      hne.symm hrs (fun hc => (cov hc).flip) hvs (OnRoute_reverse hv)).send
    rintro (_|b) h₂
    · exact h₂
    · obtain ⟨ha,hb,j,k,l,hj,hl,hcross⟩ := bracket ht hp hl (u := e.1) (v := e.2) hj h₁ h₂
      exact balanced hw hf hs ha hb hj hl hcross

end PathPrinting.Blocks.Kruskal
