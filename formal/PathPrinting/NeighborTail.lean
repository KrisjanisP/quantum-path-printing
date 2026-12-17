module

public import PathPrinting.NeighborBall
public import PathPrinting.BallTree

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid

variable {V : Type} [LinearOrder V] {c : V → ℕ} {B : Bank V c} {A R : ℕ} {x y : V}

/-- On the first layer containing the target, find any adjacent vertex
in the preceding ball. Earlier layers are recomputed from the source. -/
def findTail (B : Bank V c) (r A : ℕ) (x : V) : ℕ → V → Paid (List V)
  | 0, _ => ret []
  | k+1, y => (scan B r A (fun _ => True) x k).seq fun a => match a with
    | none => ret []
    | some S =>
      if y ∈ S then findTail B r A x k y
      else (locate B r y (fun v => decide (v ∈ S))).seq fun o => match o with
        | none => ret []
        | some z => (findTail B r A x k z).send fun l => l ++ [y]

def tailCalls (A : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => searches A k + (1 + tailCalls A k)

theorem tailCalls_nonneg (A R : ℕ) : 0 ≤ tailCalls A R := by
  induction R with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (searches_nonneg _ _) (by positivity)

theorem tailCalls_le (A R : ℕ) : tailCalls A R ≤ R*(1+searches A R) := by
  induction R with
  | zero => simp [tailCalls]
  | succ k ih =>
    rw [tailCalls]
    have h : searches A k ≤ searches A (k+1) := by unfold searches; gcongr; omega
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem findTail_length (B : Bank V c) (r A : ℕ) (x y : V) (R : ℕ)
    {l : List V} {u : ℕ} (h : (l,u) ∈ (findTail B r A x R y).support) : l.length ≤ R := by
  induction R generalizing l y u with
  | zero => simp [findTail,ret] at h; simp [h.1]
  | succ k ih =>
    rw [findTail] at h
    obtain ⟨⟨a,_⟩,_,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨⟨l',u'⟩,hb,he⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    have hl : l' = l := congrArg Prod.fst he
    subst l'
    cases a with
    | none => simp [ret] at hb; simp [hb.1]
    | some S =>
      dsimp only at hb
      split at hb
      · exact Nat.le_succ_of_le (ih _ hb)
      · obtain ⟨⟨o,_⟩,_,ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
        obtain ⟨⟨m,j⟩,hm,he'⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
        have hml : m = l := congrArg Prod.fst he'
        subst m
        cases o with
        | none => simp [ret] at hm; simp [hm.1]
        | some z =>
          obtain ⟨⟨w,i⟩,hw,hw'⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          have hwl : w ++ [y] = l := congrArg Prod.fst hw'
          rw [← hwl,List.length_append,List.length_singleton]
          exact Nat.succ_le_succ (ih _ hw)

variable [Fintype V] {G : SimpleGraph V} {L : ℝ}

theorem CoversGraph.tail_spec (h : CoversGraph B G) (r : ℕ)
    (hc : ∀ v, near G x R v → (c v:ℝ) ≤ L)
    (hA : (vertices G x R).card ≤ A) (hy : near G x R y) :
    Meets (findTail B r A x R y) (fun l => Route G x y l ∧ l.length ≤ R)
      (tailCalls A R * (10*r*Real.sqrt L)) (tailCalls A R * (3/4:ℝ)^r) := by
  let T := 10*r*Real.sqrt L
  let δ := (3/4:ℝ)^r
  have ht : 0 ≤ T := by unfold T; positivity
  have hd : 0 ≤ δ := by unfold δ; positivity
  induction R generalizing y with
  | zero =>
    have : y = x := by simpa [vertices_zero] using (mem_vertices G x 0 y).2 hy
    subst y
    rw [findTail,tailCalls,zero_mul,zero_mul]
    exact ret_meets ⟨⟨Walk.nil,by simp,by simp⟩,le_rfl⟩ le_rfl le_rfl
  | succ k ih =>
    have hc' (v : V) (hv : near G x k v) := hc v (hv.mono (by omega))
    have hsub : vertices G x k ⊆ vertices G x (k+1) :=
      fun v hv => (mem_vertices _ _ _ _).2 (((mem_vertices _ _ _ _).1 hv).mono (by omega))
    have hA' := (Finset.card_le_card hsub).trans hA
    have hs := h.scan_spec (R := k) (x := x) (fits := fun _ => True) r A
      (fun v hv _ => hc' v hv)
    rw [explore_complete G A _ x k hA' (by simp)] at hs
    have hp := tailCalls_nonneg A k
    rw [findTail,tailCalls,add_mul (searches A k),add_mul (searches A k)]
    apply hs.seq (by positivity)
    rintro a rfl
    dsimp only
    by_cases hm : y ∈ vertices G x k
    · rw [ite_eq_left hm]
      apply (ih hc' hA' ((mem_vertices _ _ _ _).mp hm)).weaken
      · exact fun _ hl => ⟨hl.1,Nat.le_succ_of_le hl.2⟩
      · change tailCalls A k * T ≤ (1+tailCalls A k)*T
        nlinarith
      · change tailCalls A k * δ ≤ (1+tailCalls A k)*δ
        nlinarith
    rw [ite_eq_right hm,add_mul,add_mul,one_mul,one_mul]
    have ht' := (h.locate_spec r y (fun v => decide (v ∈ vertices G x k))).weaken
      (fun _ q => q) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hc y hy)) (by positivity)) le_rfl
    apply ht'.seq (by positivity)
    intro o ho
    cases o with
    | none =>
      have hv := (mem_vertices G x (k+1) y).2 hy
      rw [← expand_vertices] at hv
      simp only [expand,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at hv
      obtain ⟨z,hz,ha⟩ := hv.resolve_left hm
      exact (ho _ ha.symm (decide_eq_true hz)).elim
    | some z =>
      have hz := (mem_vertices G x k z).mp (of_decide_eq_true ho.2)
      apply (ih hc' hA' hz).send
      rintro l ⟨⟨w,hw,rfl⟩,hl⟩
      have hxy : G.dist x y = k+1 := by
        have hnot : ¬ G.dist x y ≤ k := fun he => hm ((mem_vertices _ _ _ _).2 ⟨hy.1,he⟩)
        have := hy.2
        omega
      have ha := ho.1.symm
      have hlen : (w.concat ha).length = G.dist x y := by
        have := hz.2
        rw [Walk.length_concat]
        have hh := G.dist_le (w.concat ha)
        rw [Walk.length_concat] at hh
        omega
      refine ⟨⟨w.concat ha,hlen,?_⟩,?_⟩
      · simp [Walk.support_concat,List.tail_append_of_ne_nil (Walk.support_ne_nil w)]
      · simpa using Nat.succ_le_succ hl

end PathPrinting.Balls
