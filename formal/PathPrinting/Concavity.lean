module

public import PathPrinting.GraphFlow
public import PathPrinting.TreeCurrent
public import PathPrinting.MarkedMass

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

attribute [local instance] Classical.propDecidable

/-- Effective resistance, with zero used only as a disconnected default. -/
def res (N : Flow.Net V G.edgeSet) (u v : V) : ℝ :=
  if h : ∃ f, Flow.Electric N u v f then Flow.energy (Classical.choose h) else 0

theorem res_eq (N : Flow.Net V G.edgeSet) {x y : V} {f : G.edgeSet → ℝ}
    (hf : Flow.Electric N x y f) : res N x y = Flow.energy f := by
  have hex : ∃ f, Flow.Electric N x y f := ⟨f, hf⟩
  rw [res, dite_eq_left hex]
  have h1 := Flow.residual_identity (Classical.choose_spec hex) hf.1
  have h2 := Flow.residual_identity hf (Classical.choose_spec hex).1
  have hn1 := Flow.energy_nonneg (fun e => f e - Classical.choose hex e)
  have hn2 := Flow.energy_nonneg (fun e => Classical.choose hex e - f e)
  linarith

theorem res_symm (N : Flow.Net V G.edgeSet) (x y : V) : res N x y = res N y x := by
  by_cases h : ∃ f, Flow.Electric N x y f
  · obtain ⟨f, hf⟩ := h
    rw [res_eq N hf, res_eq N (Flow.electric_reverse hf), Flow.energy_neg]
  · have hn : ¬ ∃ f, Flow.Electric N y x f := by
      rintro ⟨f, hf⟩
      exact h ⟨-f, Flow.electric_reverse hf⟩
    simp [res, h, hn]

theorem res_self (N : Flow.Net V G.edgeSet) (x : V) : res N x x = 0 := by
  have he : Flow.Electric N x x (0 : G.edgeSet → ℝ) := by
    constructor
    · intro q
      simp
    · refine ⟨0, ?_⟩
      funext e
      simp [Flow.grad]
  rw [res_eq N he]
  simp [Flow.energy]

private lemma one_edge_flow (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x a : V} (ha : G.Adj x a) (f : V → ℝ) (hx : f x = 1) (ha0 : f a = 0) :
    ∃ U : G.edgeSet → ℝ, Flow.UnitFlow N x a U ∧
      (∀ e, U e = if e = (⟨s(x,a), ha⟩ : G.edgeSet) then Flow.grad N f e else 0) ∧
      (Flow.grad N f (⟨s(x,a), ha⟩ : G.edgeSet))^2 = 1 := by
  classical
  let e : G.edgeSet := ⟨s(x,a), ha⟩
  have he := hN e
  change s(N.tail e, N.head e) = s(x,a) at he
  have hor := (Sym2.mk_eq_mk_iff (p := (N.tail e, N.head e)) (q := (x,a))).mp he
  have hg : Flow.grad N f e = 1 ∨ Flow.grad N f e = -1 := by
    rcases hor with h | h
    · have h₁ : N.tail e = x := congrArg Prod.fst h
      have h₂ : N.head e = a := congrArg Prod.snd h
      left
      simp [Flow.grad, h₁, h₂, hx, ha0]
    · have h₁ : N.tail e = a := congrArg Prod.fst h
      have h₂ : N.head e = x := congrArg Prod.snd h
      right
      simp [Flow.grad, h₁, h₂, hx, ha0]
  have hsq : (Flow.grad N f e)^2 = 1 := by rcases hg with h | h <;> rw [h] <;> norm_num
  let w : G.Walk x a := Walk.cons ha Walk.nil
  have ht : w.IsTrail := by simp [w, Walk.isTrail_cons]
  obtain ⟨U, hU, hsupport, _⟩ := exists_trail_flow G N hN w ht
  have hz (d : G.edgeSet) (hd : d ≠ e) : U d = 0 := by
    by_contra hn
    have hm := (hsupport d).mp hn
    have hv : d.val = s(x,a) := by simpa [w] using hm
    exact hd (Subtype.ext hv)
  have hsum : (∑ d, U d * Flow.grad N f d) = U e * Flow.grad N f e := by
    apply Finset.sum_eq_single e
    · intro d _ hd
      simp [hz d hd]
    · simp
  have hprod : U e * Flow.grad N f e = 1 := by
    have hh := hU f
    rw [hsum, hx, ha0] at hh
    linarith
  have hval : U e = Flow.grad N f e := by
    rcases hg with h | h <;> rw [h] at hprod ⊢ <;> linarith
  refine ⟨U, hU, ?_, hsq⟩
  intro d
  change U d = if d = e then Flow.grad N f d else 0
  by_cases hd : d = e
  · subst d
    simp [hval]
  · simp [hd, hz d hd]

/-- A two-edge separator makes resistance concave at its source. -/
theorem res_concave (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x a b y : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b)
    (hr : G.Reachable x y) (f : V → ℝ) (hx : f x = 1) (hfa : f a = 0)
    (hfb : f b = 0) (hy : f y = 0)
    (hflat : ∀ ⦃u v : V⦄, G.Adj u v → s(u,v) ≠ s(x,a) → s(u,v) ≠ s(x,b) → f u = f v) :
    res N a y + res N b y ≤ 2 * res N x y := by
  classical
  let ea : G.edgeSet := ⟨s(x,a), ha⟩
  let eb : G.edgeSet := ⟨s(x,b), hb⟩
  have heab : ea ≠ eb := by
    intro h
    have he : s(x,a) = s(x,b) := congrArg Subtype.val h
    have hh := (Sym2.mk_eq_mk_iff (p := (x,a)) (q := (x,b))).mp he
    rcases hh with hh | hh
    · exact hab (congrArg Prod.snd hh)
    · have hxa : x = b := congrArg Prod.fst hh
      exact hb.ne hxa
  obtain ⟨U, hU, hUeq, hUa⟩ := one_edge_flow N hN ha f hx hfa
  obtain ⟨W, hW, hWeq, hWb⟩ := one_edge_flow N hN hb f hx hfb
  have hgrad (e : G.edgeSet) : U e + W e = Flow.grad N f e := by
    by_cases h₁ : e = ea
    · subst e
      simp [hUeq, hWeq, ea, eb, heab]
    · by_cases h₂ : e = eb
      · subst e
        simp [hUeq, hWeq, ea, eb, Ne.symm heab]
      · have hadj : G.Adj (N.tail e) (N.head e) := by
          apply G.mem_edgeSet.mp
          rw [hN e]
          exact e.property
        have hg1 : s(N.tail e, N.head e) ≠ s(x,a) := by
          rw [hN e]
          intro h
          exact h₁ (Subtype.ext h)
        have hg2 : s(N.tail e, N.head e) ≠ s(x,b) := by
          rw [hN e]
          intro h
          exact h₂ (Subtype.ext h)
        have hz : Flow.grad N f e = 0 := by
          simp [Flow.grad, hflat hadj hg1 hg2]
        simpa [hUeq, hWeq, ea, eb, h₁, h₂] using hz.symm
  have hUenergy : Flow.energy U = 1 := by
    unfold Flow.energy
    rw [Finset.sum_eq_single ea]
    · simpa [hUeq, ea] using hUa
    · intro e _ he
      simp [hUeq, ea, he]
    · simp
  have hWenergy : Flow.energy W = 1 := by
    unfold Flow.energy
    rw [Finset.sum_eq_single eb]
    · simpa [hWeq, eb] using hWb
    · intro e _ he
      simp [hWeq, eb, he]
    · simp
  obtain ⟨z, hz⟩ := (unitFlow_iff_reachable G N hN x y).mpr hr
  obtain ⟨F, hF⟩ := Flow.exists_electric hz
  have hleft : Flow.UnitFlow N a y (fun e => F e - U e) := by
    intro q
    simp only [sub_mul, Finset.sum_sub_distrib, hF.1 q, hU q]
    ring
  have hright : Flow.UnitFlow N b y (fun e => F e - W e) := by
    intro q
    simp only [sub_mul, Finset.sum_sub_distrib, hF.1 q, hW q]
    ring
  obtain ⟨A, hA⟩ := Flow.exists_electric hleft
  obtain ⟨B, hB⟩ := Flow.exists_electric hright
  have ha_bound : Flow.energy A ≤ Flow.energy (fun e => F e - U e) := by
    have := Flow.residual_identity hA hleft
    have := Flow.energy_nonneg (fun e => (F e - U e) - A e)
    linarith
  have hb_bound : Flow.energy B ≤ Flow.energy (fun e => F e - W e) := by
    have := Flow.residual_identity hB hright
    have := Flow.energy_nonneg (fun e => (F e - W e) - B e)
    linarith
  have hcross : (∑ e, F e * (U e + W e)) = 1 := by
    simp_rw [hgrad]
    rw [hF.1 f, hx, hy]
    norm_num
  have htotal : Flow.energy (fun e => F e - U e) + Flow.energy (fun e => F e - W e) =
      2 * Flow.energy F + Flow.energy U + Flow.energy W - 2 * (∑ e, F e * (U e + W e)) := by
    simp only [Flow.energy]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hUenergy, hWenergy, hcross] at htotal
  rw [res_eq N hA, res_eq N hB, res_eq N hF]
  linarith

end PathPrinting.GraphFlow
