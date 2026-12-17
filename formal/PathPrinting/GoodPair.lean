module

public import PathPrinting.ExceptionalChoice
public import PathPrinting.BandRun
public import PathPrinting.GuardBounds

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y a b u v : V}
  {p : G.Walk x y} {l : G.Walk a b} {i j : ℕ} {N : Net V G.edgeSet}
  {F : G.edgeSet → ℝ} {e : G.edgeSet} {D B ξ q M w z hat : ℝ} {f : V → ℝ}

def turn (q : ℝ) := q/1024/16

def AtStep (l : G.Walk a b) (j : ℕ) (u v : V) :=
  j < l.length ∧ l.getVert j = u ∧ l.getVert (j+1) = v

omit [Fintype V] in
theorem AtStep.forward (h : AtStep l j u v) (ha : G.Adj u v) : ha.toWalk.IsSubwalk l := by
  obtain ⟨hj,rfl,rfl⟩ := h
  rw [Walk.isSubwalk_toWalk_iff_mem_darts]
  have hl : j < l.darts.length := by simpa
  have hm := List.getElem_mem (l := l.darts) hl
  rwa [Walk.darts_getElem_eq_getVert j hl] at hm

omit [Fintype V] in
theorem AtStep.tail (h : AtStep l j u v) : u ∈ l.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨j,h.2.1,h.1.le⟩

/-- The first call uses centrality. After a successful jump the
previous width witnesses the margins; no stored width is needed. -/
def Tracks (p : G.Walk x y) (i : ℕ) (B q : ℝ) (l : G.Walk a b) (j : ℕ) :=
  l.IsSubwalk p ∧ AtStep l j (p.getVert i) (p.getVert (i+1)) ∧
    (Central l q j ∨ ∃ w : ℝ, 64 ≤ w ∧ 100*B ≤ w ∧
      (l.length:ℝ) ≤ 6*w ∧ 3*w/4 ≤ (j:ℝ) ∧ 3*w/4 ≤ (l.length:ℝ)-j)

def tracking (p : G.Walk x y) (i : ℕ) (B q : ℝ) (s : V × V) :=
  ∃ (l : G.Walk s.1 s.2) (j : ℕ), Tracks p i B q l j

theorem Protected.start (h : Protected p N e D B ξ q M i) : tracking p i B q (x,y) :=
  ⟨p,i,⟨.nil,.nil,by simp⟩,⟨h.1.1,rfl,rfl⟩,Or.inl h.1⟩

theorem Protected.loss (h : Protected p N e D B ξ q M i) (hp : p.length = G.dist x y)
    (hl : l.IsSubwalk p) (hj : AtStep l j (p.getVert i) (p.getVert (i+1)))
    (hshort : (l.length:ℝ) ≤ D*B) (hF : Electric N a b F) :
    (l.length:ℝ)-energy F < ξ*B :=
  local_deficit hp h.1.1 h.2.1 hl hj.tail hshort hF

theorem Tracks.steers (h : Tracks p i B q l j) (hp : Profile (voltage l f) l.length (energy F))
    (ht : 0 < turn q) (ht' : turn q ≤ 1/16)
    (hw : 64 ≤ w) (hs : 128*w ≤ turn q*hat)
    (hr : |hat-energy F| ≤ w/8) (hz : |z-voltage l f j| ≤ w/8)
    (hd : (l.length:ℝ)-energy F ≤ w/100) :
    turn q*hat ≤ z ∧ z ≤ (1-turn q)*hat := by
  have hj := h.2.1.1
  rcases h.2.2 with hc | ⟨w',hw',_,hn,ha,hb⟩
  · apply hp.initial hj.le _ _ hw hs ht' ht hr hz hd
    · have hleft := hc.2.1
      rw [Nat.cast_add,Nat.cast_one] at hleft
      unfold turn
      linarith
    · have hright := hc.2.2
      rw [Nat.cast_sub hj.le] at hright
      unfold turn
      linarith
  · have hh : 0 ≤ hat := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ turn q*hat) ht
    have ht1 := mul_le_of_le_one_left hh (show turn q ≤ 1 by linarith)
    have hu := hp.loss 0 l.length (Nat.zero_le _) le_rfl
    rw [hp.start,hp.finish,Nat.cast_zero] at hu
    have hww : w ≤ w' := by linarith [(abs_le.mp hr).2]
    exact hp.renew hj.le ha hb hn (by linarith) hw' ht' ht.le
      (hr.trans (by linarith)) (hz.trans (by linarith))

omit [Fintype V] in
theorem Tracks.next {a' b' : V} (h : Tracks p i B q l j) (hl : l.length = G.dist a b)
    (hn : Narrow l (voltage l f) z w a' b') (hz : |z-voltage l f j| ≤ w/8)
    (hw : 64 ≤ w) (hb : 100*B ≤ w) :
    tracking p i B q (a',b') ∧ spanSize G (a',b') ≤ 6*w := by
  obtain ⟨r,hr,_,hsize,ht⟩ := hn.segment hl
  obtain ⟨k,hk,h1,h2,h3,h4⟩ := ht j h.2.1.1.le hz
  refine ⟨⟨r,k,hr.trans h.1,⟨hk,h1.trans h.2.1.2.1,h2.trans h.2.1.2.2⟩,
    Or.inr ⟨w,hw,hb,hsize,h3,h4⟩⟩,?_⟩
  exact (Nat.cast_le.mpr (G.dist_le r)).trans hsize

end PathPrinting.Electrical
