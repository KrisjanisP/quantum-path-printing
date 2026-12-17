module

public import PathPrinting.TreeWalk
public import PathPrinting.TreeTransfer

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} {G D T U : SimpleGraph V} {key : Sym2 V → ℕ} {x y : V}
    {L K H M n d w J : ℕ} {A : ℝ} {e : V × V} {f : V → ℝ}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)} {decode : ℕ → V × V}

/-- This witness belongs only to the proof. Only the two endpoints
of the oriented step are passed between the two stages. -/
def Selected (T : SimpleGraph V) (x y : V) (f : V → ℝ) (L : ℕ) (e : V × V) : Prop :=
  ∃ p : T.Walk x y, p.IsPath ∧ p.length ≤ L ∧ Jump (Label f) p e

theorem Selected.lift (h : Selected T x y f L e) (ht : T ≤ U) : Selected U x y f L e := by
  obtain ⟨p,hp,hl,hj⟩ := h
  exact ⟨_,hp.mapLe ht,by rwa [Walk.length_mapLe],hj.map ht⟩

theorem Selected.edge (h : Selected T x y f L e) (ht : T ≤ G) :
    (core G x y).Adj e.1 e.2 := by
  obtain ⟨p,hp,_,hj⟩ := h
  exact (hj.members hp ht).1

def frontFee (d n : ℕ) := 1+n*(d+5)

def FirstRoute (D : SimpleGraph V) (key : Sym2 V → ℕ) (x y : V) (L n : ℕ) : Prop :=
  D.Reachable x y → ∃ p : (tree D key).Walk x y, p.IsPath ∧ p.length ≤ L ∧ Depth key n p

variable [Fintype V] [DecidableEq V]

def front (P : Settings) (c : V → ℕ) (J L : ℕ) (i : Fin (P.clocks+1))
    (G D : SimpleGraph V) (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V)
    (n : ℕ) (x y : V) : Paid (Option (V × V)) :=
  (ask P c J i D x y).seq fun b =>
    if b then (voltageStep P c L i G D key d decode n x y).send some else ret none

/-- A path in D at the test scale forces acceptance. Even without
one, every accepted comparison is enough to start the search. -/
theorem front_meets (h : Tuned G x y c M P i A) (hw : Bounded (core G x y) w)
    (hf : Potential G x y f) (hne : x ≠ y) (hg : Near G x y J)
    (hd : D ≤ G) (hc : Fits D key d decode)
    (hr : FirstRoute D key x y L n)
    (hj : 1 ≤ J) (hjl : J ≤ L) (hl : L ≤ M) (he : 5*P.θ < 1/24)
    (hθ : ((w:ℝ)+1)*(400*L*P.θ) ≤ G.dist x y) :
    Meets (front P c J L i G D key d decode n x y)
      (Trial (Near D x y J) (Selected (tree D key) x y f L))
      (frontFee d n*A) (frontFee d n*P.η) := by
  obtain ⟨q,hq⟩ := hg
  have hin := inside_walk (le_refl G) q (hq.trans (hjl.trans hl))
  obtain ⟨p,hp⟩ := q.reachable.exists_isPath
  have hx : OnRoute G x y x := ⟨_,hp,p.start_mem_support⟩
  have hy : OnRoute G x y y := ⟨_,hp,p.end_mem_support⟩
  have bill (a : ℝ) : (frontFee d n:ℝ)*a = a+n*((d:ℝ)+5)*a := by
    unfold frontFee
    push_cast
    ring
  have ha := h.nonneg
  have hη := h.precision.risk
  rw [front,bill,bill]
  apply (ask_meets h hd hne hj (hjl.trans hl) he (hin _ q.start_mem_support)
    (hin _ q.end_mem_support)).seq (by positivity)
  rintro (_|_) hb
  · apply ret_meets _ (by positivity) (by positivity)
    rintro ⟨r,hr⟩
    exact Bool.false_ne_true (hb.forced r (by exact_mod_cast hr))
  · obtain ⟨r,pr,hr,hn⟩ := hr hb.yes
    exact (voltageStep_meets hw hx hy hne h hf hd hc (hj.trans hjl) hl he hθ pr hr hn).send
      fun _ h => ⟨r,pr,hr,h.pull⟩

end PathPrinting.Blocks.Kruskal
