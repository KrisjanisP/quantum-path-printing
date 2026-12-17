module

public import PathPrinting.ArborIssued

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Terminal Schedule
open scoped GraphFlow

variable {n a : ℕ} (s t : Fin n) (hu : 0 < digits n) (D : ℕ) (G : SimpleGraph (Fin n))

private theorem signal_law (b : Setup (Fin n)) (hf : b.f = vertexLabels (Fin n))
    (u : Site (Fin n) (a+2)) (d : Extra (Fin n) (a+2))
    (x : Fin n) (g : TargetData (Fin n) (names (Fin n))) (i : Index (base b (seats n D) u).K) :
    let L : Line n a Bool := ⟨u.T,filterWord u d,.one x (if i.2 then g else (none,none)),
      (base b (seats n D) u).H,ComponentTest.atClock i,11,fun _ => true,false⟩
    (L.logical D (field b G u d)).Realizes L.clock
      (observe G (.pin u d x g i : Address b D a)) (steps L.clock L.prec) := by
  intro L
  let F := field b G u d
  let Q := atSite b G (seats n D) u (fun _ => false)
  have h : L.target D = if i.2 then goal b (seats n D) g else ∅ := by
    have hg : L.target D = goal b (seats n D) (if i.2 then g else (none,none)) := by
      unfold goal
      rw [hf]
      rfl
    rw [hg]
    split <;> first | rfl | exact blank_goal _ _
  change (WalkReadout.single F x (seats n D) Q.H (L.target D)).Realizes _ _ _
  rw [h]
  exact WalkReadout.single_law _ _ _ _ _ _ (ComponentTest.prob_range _ Q.H _ _)

theorem order_sound (hne : s ≠ t) (ha : a+22 ≤ digits n)
    (i : Address (numbered s t hu) D a) (hi : opOK i) :
    (order (numbered s t hu) D i).Sound G D hu (observe G i) (debit i) := by
  let b := numbered s t hu
  let p : G.Walk s s := .nil
  let c := seats n D
  have ha' : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n)) := ha
  have hw (u : Site (Fin n) (a+2)) (d : Extra (Fin n) (a+2)) :
      Adapter.Keeps G (field b G u d) (FilterData.accept hu (filterWord u d)) :=
    filterWord_keeps b G (by omega) rfl u d
  cases i with
  | reserve w => exact ⟨rfl,rfl⟩
  | draw =>
    refine ⟨?_,rfl⟩
    rw [fairPair_eq,observe,SeedWalk.uniformCall,PMF.map_comp]
    exact PMF.map_id _
  | scale i j =>
    have hb : i.val ≤ scaleCap (population n) := Nat.le_of_lt_succ i.isLt
    have hm : scaleCap (population n) ≤ 2*digits n :=
      (scheme_window p 0 (a+2) (by omega) (by omega)).2.2.2.2.2.1
    have hl : i.val ≤ 21*digits n := by omega
    refine ⟨⟨Nat.zero_le _,fun he => (hne he).elim,log_eq ⟨i.val,rfl⟩,
      Nat.pow_le_pow_right (by decide : 0 < 2) hl,tick_ge _,terminal_room p ha j,
      (by decide : 10 ≤ 17)⟩,
      G,le_rfl,fun _ _ h => iff_of_true rfl h,?_⟩
    exact WalkReadout.pair_law _ G s t c (dyadic i) (Slots.probeSign j.2) 10
      (Slots.probeSign_eq _) ((terminalLayout G s t c (dyadic i)).probeP_mem _ 10 _ j)
  | root T z j =>
    change SizeOK (Fin n) T at hi
    have hl : T ≤ 2^(21*digits n) := by
      apply hi.1.trans
      apply (Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by decide : 1 < 2) (population n))).trans
      change 2^3 * 2^(digits n) ≤ _
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    let F := roots b G T z
    refine ⟨⟨hi.1,fun he => (hne he).elim,log_eq hi.2,hl,tick_ge _,terminal_room p ha j,
      (by decide : 10 ≤ 17)⟩,F,G.deleteEdges_le _,rootWord_keeps b G (by omega) rfl T z,?_⟩
    exact WalkReadout.pair_law _ F s t c T (Slots.probeSign j.2) 10
      (Slots.probeSign_eq _) ((terminalLayout F s t c T).probeP_mem _ 10 _ j)
  | pin u d x g i =>
    change SizeOK (Fin n) u.T at hi
    obtain ⟨hh,hj,_⟩ := site_room b c u hi ha
    have h : (base b c u).H ≤ 2^(21*digits n) :=
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hh
    exact ⟨⟨hi.1,trivial,log_eq ⟨(base b c u).b,rfl⟩,h,ComponentTest.atClock_ge i,hj i,
      (by decide : 11 ≤ 17)⟩,_,field_le b G u d,hw u d,signal_law D G b rfl u d x g i⟩
  | pair u i j f x y =>
    change SizeOK (Fin n) u.T at hi
    obtain ⟨hh,_,hj⟩ := site_room b c u hi ha
    let Q := atSite b G c u (fun _ => false)
    have hp : ∃ q : ℕ, (base b c u).size j f = 2^q := by
      cases f
      · exact ⟨j.val,rfl⟩
      · exact ⟨2+j.val,(pow_add 2 2 j.val).symm⟩
    exact ⟨⟨hi.1,fun _ => rfl,log_eq hp,((base b c u).size_bounds j f).2.trans hh,
      longClock_ge _,hj i,le_rfl⟩,_,field_le b G u .unchanged,hw u .unchanged,
      Q.testReadout_law (.inr (i,.inr (j,f,x,y)))⟩
  | flag u i =>
    change SizeOK (Fin n) u.T at hi
    obtain ⟨hh,_,hj⟩ := site_room b c u hi ha
    exact ⟨⟨hi.1,fun _ => rfl,log_eq ⟨i.2.1.val,rfl⟩,
      ((base b c u).size_bounds i.2.1 false).2.trans hh,longClock_ge _,hj i.1,le_rfl⟩,
      _,field_le b G u .unchanged,hw u .unchanged,flag_law b D G u i⟩

end PathPrinting.Forest.Arbor
