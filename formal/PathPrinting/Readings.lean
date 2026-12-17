module

public import PathPrinting.Search
public import PathPrinting.Fixed

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

/-- Means for the Bernoulli streams. A reading at coincident terminals
is answered directly in `signal`, without consulting the table. -/
def mean : Q.Estimates
  | .inl t => ComponentTest.prob (Q.one G Q.root) Q.H ∅ t
  | .inr (i,.inl (e,x,y)) =>
    ComponentTest.prob (Q.one (Q.remove e) x) Q.H {y} (i,true)
  | .inr (i,.inr (j,extra,x,y)) =>
    ‖minus (Q.two x y (Q.size j extra)) (Q.size j extra) i‖^2

lemma mean_range (t : Q.Test) : Q.mean t ∈ Set.Icc (0:ℝ) 1 := by
  rcases t with t | ⟨i,⟨e,x,y⟩ | ⟨j,f,x,y⟩⟩
  · exact ComponentTest.prob_range _ _ _ _
  · exact ComponentTest.prob_range _ _ _ _
  · have hm := minus_norm (Q.two x y (Q.size j f)) (Q.size j f) i
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by norm_num)⟩

def Accurate (est : Q.Estimates) : Prop :=
  ∀ t, |est t - Q.mean t| ≤ 1/65536

def Ready (i : Q.Clock) : Prop := (Q.H:ℝ)*Q.volume ≤ (tick i:ℝ)^2

theorem calibrate (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est) :
    ∃ i, Q.stop est = some i ∧ Q.Ready i ∧
      Q.volume ≤ (tick i:ℝ)^2 / Q.H ∧ (tick i:ℝ)^2 / Q.H ≤ 1024 * Q.volume := by
  have hH : (1:ℝ) ≤ Q.H := by exact_mod_cast Q.H_pos
  let e : Index Q.K → ℝ := fun t => est (.inl t)
  have he (t : Index Q.K) :
      |e t - ComponentTest.ideal (Q.one G Q.root) Q.H ∅ t| ≤ 1/512 := by
    have h := abs_sub_le (e t) (Q.mean (.inl t)) (ComponentTest.ideal (Q.one G Q.root) Q.H ∅ t)
    exact h.trans ((add_le_add (ha (.inl t)) (ComponentTest.bias (Q.one G Q.root)
      Q.H ∅ t)).trans (by norm_num))
  obtain ⟨i,b,hi,hl,hu,_,_⟩ := ComponentTest.correct (Q.one G Q.root) Q.weight Q.H ∅ 1
    hH Q.weight_nonneg (Q.volume_ge hQ) (Q.one_valid hQ G le_rfl Q.root) (net_ok G)
    (hQ.diameter _ Reachable.rfl) hQ.cap e he
  obtain ⟨j,hj,hij⟩ := Option.map_eq_some_iff.mp hi
  refine ⟨i,hj.trans (congrArg some (congrArg Prod.fst hij)),?_,hl,hu⟩
  rw [Ready,mul_comm]
  exact (le_div_iff₀ (by linarith : 0 < (Q.H:ℝ))).mp hl

theorem present_correct (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (e : Option G.edgeSet) (x y : V)
    (hx : G.Reachable Q.root x) :
    Q.present est i e x y = true ↔ (Q.remove e).Reachable x y := by
  let F := Q.remove e
  let L := Q.one F x
  let t : Q.Test := .inr (i,.inl (e,x,y))
  have hb : |est t - ComponentTest.ideal L Q.H {y} (i,true)| ≤ 1/512 :=
    (abs_sub_le _ (Q.mean t) _).trans ((add_le_add (ha t)
      (ComponentTest.bias L Q.H {y} (i,true))).trans (by norm_num))
  have he : |est t - L.oneReading Q.H (4*(tick i:ℝ)) {y}| ≤ 1/512 := by
    simpa [ComponentTest.ideal, ComponentTest.atClock] using hb
  have hF : F ≤ G := deleteEdges_le _
  have h := filtered_target hQ.acyclic hF L hx Q.weight Q.H (tick i) {y} (est t)
    (by exact_mod_cast Q.H_pos) (by exact_mod_cast tick_ge i)
    Q.weight_nonneg (Q.one_valid hQ F hF x) (net_ok F) hQ.diameter hi he
  change decide (1/8 < est t) = true ↔ F.Reachable x y
  rw [decide_eq_true_eq,← not_le,h,not_not]
  simp [L,one,Layout.layout]

variable {x y : V}

theorem signal_correct (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (j : Q.Scale) (extra : Bool)
    (p : G.Walk x y) (hp : p.IsPath) (hx : G.Reachable Q.root x) :
    |Q.signal est i j extra x y - (Q.size j extra:ℝ) / (Q.size j extra + (p.length:ℝ))| ≤
      1/10000 := by
  classical
  obtain ⟨hl,hu⟩ := Q.size_bounds j extra
  have hh : (0:ℝ) < Q.size j extra := by exact_mod_cast (show 0 < Q.size j extra from hl)
  have hu' : (Q.size j extra:ℝ) ≤ 16*Q.H := by exact_mod_cast hu
  by_cases h : x = y
  · subst y
    have he : p.length = 0 := by simp [forest_dist hQ.acyclic p hp]
    simp [signal, he, div_self hh.ne']
  let L := Q.two x y (Q.size j extra)
  have hv := Q.two_valid hQ x y _ h hl
  have hb := fixed_plus L Q.weight Q.root Q.H (Q.size j extra) i hh hu'
    Q.weight_nonneg hv (net_ok G) hx (hx.trans p.reachable) hi
  rw [signal, ite_eq_right h]
  exact fixed_signal L Q.weight _ i hh Q.weight_nonneg hv (net_ok G) hQ.acyclic
    p hp hb.1 _ (ha (.inr (i,.inr (j,extra,x,y))))

theorem scale_correct (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (p : G.Walk x y) (hp : p.IsPath)
    (hx : G.Reachable Q.root x) (hpos : 0 < p.length) :
    (p.length:ℝ)/2 ≤ (2:ℝ)^(Q.scaleAt est i x y).val ∧
      (2:ℝ)^(Q.scaleAt est i x y).val ≤ 4*p.length := by
  have hp1 : (1:ℝ) ≤ p.length := by exact_mod_cast hpos
  obtain ⟨w, hw, hlen⟩ := hQ.diameter x hx y p.reachable
  have he : w = p := Subtype.mk.inj (hQ.acyclic.subsingleton_path x y |>.elim
    ⟨w, hw⟩ ⟨p,hp⟩)
  rw [he] at hlen
  have hb : 2*(p.length:ℝ) ≤ (2:ℝ)^(Q.b+1) := by
    simp only [H,Nat.cast_pow,Nat.cast_ofNat] at hlen
    rw [pow_succ]
    linarith
  refine (crossing_spec (K := Q.b+1) (fun j => Q.signal est i j false x y)
    p.length hp1 hb ?_).2.2
  intro j
  have hs := Q.signal_correct hQ est ha i hi j false p hp hx
  simp only [size, Bool.false_eq_true, ite_false, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact hs.trans_lt (by norm_num)

theorem sides_at (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (p : G.Walk x y) (hp : p.IsPath)
    (hx : G.Reachable Q.root x) (hpos : 0 < p.length) (j : Q.Scale)
    (hl : (p.length:ℝ)/2 ≤ (2:ℝ)^j.val) (hu : (2:ℝ)^j.val ≤ 4*p.length) :
    AccurateSides p (Q.lengthAt est i j) := by
  intro a b w hw
  have hw' := Walk.isPath_of_isSubwalk hw hp
  obtain ⟨l,r,he⟩ := hw
  have hlen : w.length ≤ p.length := by rw [he]; simp; omega
  have hs := Q.signal_correct hQ est ha i hi j true w hw' (hx.trans l.reachable)
  simp only [size, ite_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  exact length_estimate (by exact_mod_cast hpos) hl hu (Nat.cast_nonneg w.length)
    (by exact_mod_cast hlen) hs

theorem sides_correct (hQ : Q.Valid) (est : Q.Estimates) (ha : Q.Accurate est)
    (i : Q.Clock) (hi : Q.Ready i) (p : G.Walk x y) (hp : p.IsPath)
    (hx : G.Reachable Q.root x) (hpos : 0 < p.length) :
    AccurateSides p (Q.lengthAt est i (Q.scaleAt est i x y)) := by
  obtain ⟨hl,hu⟩ := Q.scale_correct hQ est ha i hi p hp hx hpos
  exact Q.sides_at hQ est ha i hi p hp hx hpos _ hl hu

end PathPrinting.Forest.Search
