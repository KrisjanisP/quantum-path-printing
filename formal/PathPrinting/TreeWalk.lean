module

public import PathPrinting.TreeMove

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph GraphFlow Electrical Balls Paid
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {key : Sym2 V → ℕ}
    {x y z o t a b : V} {S : Set V} {n d H M K L R w : ℕ} {A : ℝ} {decode : ℕ → V × V}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

def Covered (G D : SimpleGraph V) (x y : V) (S : Set V) (L K : ℕ) : Prop :=
  ∀ z ∈ S, x ≠ z → y ≠ z → Test (puncture G z) x y (128*(L:ℝ)) true →
    ∀ b, Test (puncture D z) x y K b → b = true

theorem coverage (hw : Bounded (core G x y) w) (hs : Passage G x y S a b)
    (hk : (w+1)*(2*(128*L)) ≤ K) :
    ∃ W : Set (G.Walk x y), W.Finite ∧ W.ncard ≤ 5*w+3 ∧
      (∀ p ∈ W, p.IsPath ∧ p.length ≤ (w+1)*(2*(128*L))) ∧
      ∀ D : SimpleGraph V, (∀ p ∈ W, ∀ e ∈ p.edges, e ∈ D.edgeSet) → Covered G D x y S L K := by
  obtain ⟨W,hW,hn,hl,hr⟩ := hs.backups hw L
  refine ⟨W,hW,hn,fun p hp => ⟨(hl p hp).1,?_⟩,?_⟩
  · exact_mod_cast (hl p hp).2
  · exact fun D hd z hz hx hy ht => hr D hd z hz hx hy ht K (by exact_mod_cast hk)

theorem Covered.flip (h : Covered G D x y S L K) : Covered G D y x S L K := by
  have rev {D : SimpleGraph V} {b : Bool} {r : ℝ} (ht : Test D y x r b) : Test D x y r b := by
    cases b with
    | true =>
      obtain ⟨u,hu,hl⟩ := ht
      exact ⟨u,⟨hu.1,resistance_symm.mp hu.2.1,fun v hv => hu.2.2 v (resistance_symm.mp hv)⟩,hl⟩
    | false =>
      obtain ⟨u,hu,hl⟩ := ht
      exact ⟨u,hu,resistance_symm.mp hl⟩
  exact fun z hz hy hx ht b hb => h z hz hx hy (rev ht) b (rev hb)

structure Room (L K R H M : ℕ) : Prop where
  pos : 1 ≤ L
  second : 1 ≤ K
  probe : 1 ≤ H
  initial : 128*L ≤ M
  check : K ≤ M
  zone : L+L+R+H ≤ M

def sideFee (d n w : ℕ) := (w+1)*(2+fee d n)

variable [DecidableEq V]

theorem side_meets {live : Prop} {p : (tree D key).Walk x y} (h : Tuned G o t c M P i A)
    (hw : Bounded (core G x y) w) (hd : D ≤ G) (hc : Fits D key d decode)
    (hr : Limits G D x y key L ((w+1)*(2*K)) R H n)
    (hm : Room L K R H M) (he : 5*P.θ < 1/24)
    (hnear : Near G o x L) (hp : p.IsPath) (hl : p.length ≤ L) (hne : x ≠ y)
    (hs : Block (core G x y) S) (hcov : live → Covered G D x y S L K)
    (hz : z ∈ S) (ho : OnRoute (tree D key) x y z) :
    Meets (outward (poll P c L K H i G D key d decode n x y) (w+1) z)
      (Trial live (fun m => Reached G (tree D key) x y z S L (some m)))
      (sideFee d n w*A) (sideFee d n w*P.η) := by
  have htg := (tree_le D key).trans hd
  have hzone := hm.zone
  have hin := hnear.inside htg hl (by omega : L+L ≤ M)
  have ht := h.nonneg
  have hη := h.precision.risk
  have bill (a : ℝ) : (sideFee d n w:ℝ)*a = ((w+1:ℕ):ℝ)*((2+fee d n)*a) := by
    simp only [sideFee,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc]
  rw [bill,bill]
  apply outward_meets (forest hc.inj) htg hw hs hz ho (by positivity) (by positivity)
  intro u hu hru
  exact poll_meets h hd hne hm.pos hm.second hm.initial hm.check he
    (hin _ p.start_mem_support) (hin _ p.end_mem_support) (fun h => hcov h u hu)
    (hr.advance h hd hw hc hm.probe he hnear hm.zone hp hl hru hne)

end PathPrinting.Blocks.Kruskal
