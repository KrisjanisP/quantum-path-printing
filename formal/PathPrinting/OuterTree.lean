module

public import PathPrinting.OuterUse

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer.Engine
open Kruskal Electrical SimpleGraph Locality Balls Paid Portal

variable {V E : Type} [DecidableEq V] [Fintype V] {M : E → Type} {c : Engine V E M}
    {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {w : ℕ} {f g : Span p.length → ℝ} {δ ε : ℝ}

/-- Every successful split consumes a positive middle interval.
The child lengths can be zero, and only the positive ones are billed. -/
theorem Reliable.film (h : Reliable c p w f g δ ε) (k i j : ℕ)
    (hi : i ≤ j) (hj : j ≤ p.length) (hf : funds w k i j) :
    Ensures (c.film k (p.getVert i) (p.getVert j))
      (fun z t => Delivered G (p.getVert i) (p.getVert j) z ∧ Packed (f+g) i j k t)
      (((j-i:ℕ):ℝ)*(δ+ε)) := by
  have hd := h.cutRisk
  have he := h.middleRisk
  induction k generalizing i j
  all_goals
    rcases hi.eq_or_lt with rfl|hlt
    · rw [film_self]
      exact ensures_ret ⟨⟨rfl,.nil,by simp,rfl⟩,.inl ⟨rfl,rfl⟩⟩ (by simp)
    let I : Span p.length := ⟨i,j,hlt,hj⟩
  case zero => exact ((show Enough (fraction w) I 0 from hf).ne_zero rfl).elim
  case succ k ih =>
    have hne : p.getVert i ≠ p.getVert j :=
      (dist_ne_zero_iff_ne_and_reachable.mp ((length h.shortest hlt.le hj).trans_ne I.pos.ne')).1
    have hl : (1:ℝ) ≤ I.len := by exact_mod_cast I.pos
    have hδ : 0 ≤ I.len*(δ+ε)-δ :=
      sub_nonneg.mpr ((le_add_of_nonneg_right he).trans (le_mul_of_one_le_left (by positivity) hl))
    have hx : Ensures (c.cut (p.getVert i) (p.getVert j))
        (fun z t => c.Good G (p.getVert i) (p.getVert j) w (g I) ε z ∧ t ≤ f I) δ := h.valid I
    rw [Engine.film,ite_eq_right hne]
    refine Ensures.weaken ?_ (fun _ _ h => h)
      (le_of_eq (show δ+(I.len*(δ+ε)-δ) = ((j-i:ℕ):ℝ)*(δ+ε) by
        change δ+(I.len*(δ+ε)-δ) = I.len*(δ+ε)
        ring))
    refine hx.seq hδ ?_
    rintro (_|⟨e,a,b⟩) t ⟨hc,ht⟩
    · exact hc.elim
    obtain ⟨hs,hm⟩ := hc
    obtain ⟨r,u,hr,hu,hj',rfl,rfl,h₁,h₂⟩ := split h.shortest I hs
    have ll := ih I.left r hr (hu.le.trans (hj'.trans hj)) (child_funds (I := I) hf h₁)
    have rr := ih u I.right hj' hj (child_funds (I := I) hf h₂)
    have mid : Ensures (c.middle e (p.getVert i) (p.getVert j) (p.getVert r) (p.getVert u))
        (fun z t => Delivered G (p.getVert r) (p.getVert u) z ∧ t ≤ g I) ε := hm
    refine Ensures.weaken ?_ (fun _ _ h => h) (risk_rest hd he hr hu hj')
    refine ensures_follow ll (fun _ _ h => h.1.1) (by positivity) ?_
    rintro l x ⟨hl,hl'⟩
    refine ensures_follow mid (fun _ _ h => h.1.1) (by positivity) ?_
    rintro m y ⟨hm,hm'⟩
    refine rr.weaken ?_ le_rfl
    rintro q z ⟨hq,hq'⟩
    exact ⟨⟨hq.1,join_route h.shortest hr hu.le hj' hj hl.2 hm.2 hq.2⟩,
      stack_price ht hm' hl' hq' hu.le⟩

end PathPrinting.Blocks.Outer.Engine
