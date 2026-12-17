module

public import PathPrinting.BallSamples
public import PathPrinting.BallCheck

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open GraphFlow SimpleGraph
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {b A i j n : ℕ} {α γ H J ε : ℝ} {c : V → ℝ}

def pad {X : Type} (x : X) (v : Fin n → X) (l : ℕ) : X :=
  if h : l < n then v ⟨l,h⟩ else x

def emptyCheck (x : V) : Check V := ⟨x,false,0,0,0⟩

/-- Pick the earliest minimizing retained occurrence. A second bounded
exploration extracts just the inner ball. No hidden index is used. -/
def pick (G : SimpleGraph V) (x : V) (b A : ℕ) (γ J : ℝ) (c : V → ℝ)
    (d : Fin n → Option G.edgeSet) (r : Fin n → Check V) : Finset V := by
  classical
  let q := pad (emptyCheck x) r
  let wins := (kept (pad none d) q γ n).filter
    (fun l => Wins (pad none d) q γ n l)
  exact if h : wins.Nonempty then
    (explore G A (fun v => c v ≤ J^2) (q (wins.min' h)).center (coreRadius b)).getD ∅
  else ∅

theorem Window.position_room (S : Scale γ ((j-i : ℕ):ℝ) H) (W : Window p b A α i j x y)
    (hc : Room G x c H J) {k : ℕ} (hi : i ≤ k) (hj : k ≤ j) {v : V}
    (hv : near G (p.getVert k) (boundaryRadius b) v) : c v ≤ J^2 := by
  obtain ⟨u,_,hu⟩ := segment_exists p hi (hj.trans W.right)
  have h : near G (p.getVert i) (k-i) (p.getVert k) :=
    ⟨u.reachable,(G.dist_le u).trans_eq hu⟩
  have hr := W.leftNear.symm.trans (h.trans hv)
  apply hc
  apply clockBall_iff.mpr
  refine ⟨hr.1,le_trans ?_ (mul_le_mul_of_nonneg_left S.lower (by norm_num))⟩
  have hl := W.long
  have ht := (long_bounds W.promise.pos W.promise.small (le_refl (minimumLength b α))).2.1
  have hd := hr.2
  exact_mod_cast (show G.dist x v ≤ 16*(j-i) by omega)

theorem Window.pick (W : Window p b A α i j x y) (S : Scale γ ((j-i : ℕ):ℝ) H)
    (hu : γ ≤ threshold b A α) (tol : Tolerance α γ ε) (hc : Room G x c H J)
    {d : Fin n → Option G.edgeSet} {r : Fin n → Check V} (hd : Covers p b i j d)
    (hr : ∀ l, ∀ e, d l = some e → (r l).Sound G x y b A γ H J ε c e) :
    Divider p b A i j (fraction γ) (Balls.pick G x b A γ J c d r) := by
  classical
  let q := pad (emptyCheck x) r
  let ω := pad none d
  let wins := (kept ω q γ n).filter (fun l => Wins ω q γ n l)
  have hs : ∀ l < n, ∀ e, ω l = some e → (q l).Sound G x y b A γ H J ε c e := by
    intro l hl
    simpa [ω,q,pad,hl] using hr ⟨l,hl⟩
  obtain ⟨l,hl⟩ := hd
  obtain ⟨⟨m,hm⟩,hw⟩ := W.choose S hu tol hc hs
    ⟨l.val,l.isLt,by simpa [ω,pad] using hl⟩
  have hn : wins.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨hm.1,hm⟩⟩
  have hg := hw (wins.min' hn) (Finset.mem_filter.mp (wins.min'_mem hn)).2
  obtain ⟨k,hi,hj,_,_,hz⟩ := hg.position
  let z := (q (wins.min' hn)).center
  have hfits (a : V) (ha : near G z (coreRadius b) a) : c a ≤ J^2 :=
    W.position_room S hc hi.le hj.le (hz _ ((mem_vertices _ _ _ _).mpr ha))
  change Divider _ _ _ _ _ _ (if h : wins.Nonempty then
    (explore G A (fun v => c v ≤ J^2) (q (wins.min' h)).center (coreRadius b)).getD ∅ else ∅)
  rw [dite_eq_left hn,explore_complete G A _ z _ hg.card hfits]
  exact hg

end PathPrinting.Balls
