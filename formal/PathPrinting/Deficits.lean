module

public import PathPrinting.GraphFlow
public import PathPrinting.Voltage
public import PathPrinting.MarkedPath

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

attribute [local instance] Classical.propDecidable

/-- Loss of a directed path edge relative to one unit of voltage drop. -/
def dartLoss (f : V → ℝ) (d : G.Dart) : ℝ := 1 - (f d.fst - f d.snd)

/-- Total directed loss along a walk, with multiplicity. -/
def walkLoss (f : V → ℝ) {a b : V} (w : G.Walk a b) : ℝ :=
  (w.darts.map (dartLoss f)).sum

omit [Fintype V] in
theorem walkLoss_eq (f : V → ℝ) {a b : V} (w : G.Walk a b) :
    walkLoss f w = (w.length : ℝ) - (f a - f b) := by
  induction w with
  | nil => simp [walkLoss]
  | @cons a b c h w ih =>
    simp only [walkLoss, Walk.darts_cons, List.map_cons, List.sum_cons, dartLoss,
      Walk.length_cons, Nat.cast_add, Nat.cast_one] at *
    linarith

theorem dartLoss_nonneg (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F)
    (f : V → ℝ) (hf : F = Flow.grad N f) (d : G.Dart) : 0 ≤ dartLoss f d := by
  let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have he := hN e
  change s(N.tail e, N.head e) = s(d.fst, d.snd) at he
  have hor := (Sym2.mk_eq_mk_iff (p := (N.tail e, N.head e))
    (q := (d.fst, d.snd))).mp he
  have hab := Flow.electric_current_abs_le_one hF e
  have hb : -1 ≤ F e ∧ F e ≤ 1 := abs_le.mp hab
  rcases hor with h | h
  · have h₁ : N.tail e = d.fst := congrArg Prod.fst h
    have h₂ : N.head e = d.snd := congrArg Prod.snd h
    rw [hf] at hb
    simp only [Flow.grad, h₁, h₂] at hb
    dsimp [dartLoss]
    linarith
  · have h₁ : N.tail e = d.snd := congrArg Prod.fst h
    have h₂ : N.head e = d.fst := congrArg Prod.snd h
    rw [hf] at hb
    simp only [Flow.grad, h₁, h₂] at hb
    dsimp [dartLoss]
    linarith

/-- Reciprocity bounds any connected pair's drop by its resistance. -/
theorem voltage_le_subflow_energy (N : Flow.Net V G.edgeSet)
    {x y a b : V} {F A : G.edgeSet → ℝ} (hF : Flow.Electric N x y F)
    (f : V → ℝ) (hf : F = Flow.grad N f) (hA : Flow.Electric N a b A) :
    f a - f b ≤ Flow.energy A := by
  obtain ⟨g, hg⟩ := hA.2
  have hrec : f a - f b = g x - g y := by
    rw [← hA.1 f, ← hF.1 g, hf, hg]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hrec]
  exact (le_abs_self _).trans (Flow.electric_potential_abs_le hA.1 hg hF.1)

theorem deficit_le_walkLoss (N : Flow.Net V G.edgeSet)
    {x y a b : V} {F A : G.edgeSet → ℝ} (hF : Flow.Electric N x y F)
    (f : V → ℝ) (hf : F = Flow.grad N f) (hA : Flow.Electric N a b A)
    (w : G.Walk a b) : (w.length : ℝ) - Flow.energy A ≤ walkLoss f w := by
  rw [walkLoss_eq]
  have := voltage_le_subflow_energy N hF f hf hA
  linarith

omit [Fintype V] in
private lemma darts_nodup {a b : V} (w : G.Walk a b) (hw : w.IsPath) : w.darts.Nodup := by
  apply List.Nodup.of_map Dart.edge
  simpa [← Walk.edges_eq_map_darts] using hw.isTrail.edges_nodup

/-- The sum of losses over edge-disjoint subwalks is at most the path loss. -/
theorem sum_walkLoss_le (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F) (f : V → ℝ)
    (hf : F = Flow.grad N f) {ι : Type*} (I : Finset ι) (a b : ι → V)
    (w : ∀ i, G.Walk (a i) (b i))
    (hw : ∀ i ∈ I, (w i).IsSubwalk p)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (w i).edges.Disjoint (w j).edges) :
    ∑ i ∈ I, walkLoss f (w i) ≤ walkLoss f p := by
  classical
  let ds : ι → Finset G.Dart := fun i => (w i).darts.toFinset
  have hdis : (↑I : Set ι).PairwiseDisjoint ds := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro d hdi hdj
    have hdi' : d ∈ (w i).darts := List.mem_toFinset.mp hdi
    have hdj' : d ∈ (w j).darts := List.mem_toFinset.mp hdj
    have he1 : d.edge ∈ (w i).edges := by
      rw [Walk.edges_eq_map_darts]
      exact List.mem_map_of_mem hdi'
    have he2 : d.edge ∈ (w j).edges := by
      rw [Walk.edges_eq_map_darts]
      exact List.mem_map_of_mem hdj'
    exact (List.disjoint_left.mp (hd i hi j hj hij)) he1 he2
  have hsub : I.biUnion ds ⊆ p.darts.toFinset := by
    intro d hdmem
    obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.mp hdmem
    exact List.mem_toFinset.mpr ((hw i hi).darts_subset (List.mem_toFinset.mp hdi))
  have heq (i : ι) (hi : i ∈ I) : ∑ d ∈ ds i, dartLoss f d = walkLoss f (w i) := by
    exact List.sum_toFinset _ (darts_nodup (w i) (Walk.isPath_of_isSubwalk (hw i hi) hp))
  have hpath : ∑ d ∈ p.darts.toFinset, dartLoss f d = walkLoss f p :=
    List.sum_toFinset _ (darts_nodup p hp)
  calc
    ∑ i ∈ I, walkLoss f (w i) = ∑ i ∈ I, ∑ d ∈ ds i, dartLoss f d := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (heq i hi).symm
    _ = ∑ d ∈ I.biUnion ds, dartLoss f d := (Finset.sum_biUnion hdis).symm
    _ ≤ ∑ d ∈ p.darts.toFinset, dartLoss f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => dartLoss_nonneg N hN hF f hf d)
    _ = walkLoss f p := hpath

/-- The path loss is exactly its electrical deficit. -/
theorem walkLoss_eq_deficit (N : Flow.Net V G.edgeSet) {x y : V}
    (p : G.Walk x y) {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F)
    (f : V → ℝ) (hf : F = Flow.grad N f) :
    walkLoss f p = (p.length : ℝ) - Flow.energy F := by
  rw [walkLoss_eq, Flow.potential_diff_eq_energy hF.1 (fun e => Or.inr (congrFun hf e))]

/-- Electrical deficits of pairwise edge-disjoint subwalks are superadditive. -/
theorem sum_deficits_le (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F) (f : V → ℝ)
    (hf : F = Flow.grad N f) {ι : Type*} (I : Finset ι) (a b : ι → V)
    (w : ∀ i, G.Walk (a i) (b i)) (A : ι → G.edgeSet → ℝ)
    (hw : ∀ i ∈ I, (w i).IsSubwalk p)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (w i).edges.Disjoint (w j).edges)
    (hA : ∀ i ∈ I, Flow.Electric N (a i) (b i) (A i)) :
    ∑ i ∈ I, ((w i).length - Flow.energy (A i)) ≤ (p.length : ℝ) - Flow.energy F := by
  have hdrop : f x - f y = Flow.energy F :=
    Flow.potential_diff_eq_energy hF.1 (fun e => Or.inr (congrFun hf e))
  calc
    ∑ i ∈ I, ((w i).length - Flow.energy (A i)) ≤ ∑ i ∈ I, walkLoss f (w i) :=
      Finset.sum_le_sum fun i hi => deficit_le_walkLoss N hF f hf (hA i hi) (w i)
    _ ≤ walkLoss f p := sum_walkLoss_le N hN p hp hF f hf I a b w hw hd
    _ = (p.length : ℝ) - Flow.energy F := by rw [walkLoss_eq, hdrop]

/-- Every subwalk's loss is bounded by the total path deficit. -/
theorem subwalk_voltage_bounds (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y a b : V} (p : G.Walk x y) (hp : p.IsPath)
    {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F) (f : V → ℝ)
    (hf : F = Flow.grad N f) (w : G.Walk a b) (hw : w.IsSubwalk p) :
    (w.length : ℝ) - ((p.length : ℝ) - Flow.energy F) ≤ f a - f b ∧
      f a - f b ≤ (w.length : ℝ) := by
  classical
  have hwp := Walk.isPath_of_isSubwalk hw hp
  have hsub : w.darts.toFinset ⊆ p.darts.toFinset := by
    intro d hd
    exact List.mem_toFinset.mpr (hw.darts_subset (List.mem_toFinset.mp hd))
  have hbound : walkLoss f w ≤ walkLoss f p := by
    unfold walkLoss
    rw [← List.sum_toFinset (dartLoss f) (darts_nodup w hwp),
      ← List.sum_toFinset (dartLoss f) (darts_nodup p hp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => dartLoss_nonneg N hN hF f hf d)
  have hzero : 0 ≤ walkLoss f w := by
    unfold walkLoss
    rw [← List.sum_toFinset (dartLoss f) (darts_nodup w hwp)]
    exact Finset.sum_nonneg fun d _ => dartLoss_nonneg N hN hF f hf d
  have hdrop : f x - f y = Flow.energy F :=
    Flow.potential_diff_eq_energy hF.1 (fun e => Or.inr (congrFun hf e))
  simp only [walkLoss_eq, hdrop] at hbound
  rw [walkLoss_eq] at hzero
  constructor <;> linarith

/-- The electrical deficit of a simple path is nonnegative. -/
theorem path_deficit_nonneg (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F) :
    0 ≤ (p.length : ℝ) - Flow.energy F := by
  obtain ⟨T, hT, hten, _, _⟩ := exists_path_flow G N hN p hp
  have hid := Flow.residual_identity hF hT
  have hn := Flow.energy_nonneg (fun e => T e - F e)
  rw [hten] at hid
  linarith

/-- The energy outside a simple path is at most its electrical deficit. -/
theorem off_path_energy_le_deficit (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {F : G.edgeSet → ℝ} (hF : Flow.Electric N x y F) :
    ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => e.val ∉ p.edges), (F e)^2 ≤
      (p.length : ℝ) - Flow.energy F := by
  classical
  obtain ⟨T, hT, hten, htsupp, _⟩ := exists_path_flow G N hN p hp
  have hid := Flow.residual_identity hF hT
  have hbound : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => e.val ∉ p.edges), (F e)^2) ≤
      Flow.energy (fun e => T e - F e) := by
    unfold Flow.energy
    calc
      _ = ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => e.val ∉ p.edges), (T e - F e)^2 := by
        apply Finset.sum_congr rfl
        intro e he
        have he' := (Finset.mem_filter.mp he).2
        have hz : T e = 0 := by
          by_contra hn
          exact he' ((htsupp e).mp hn)
        simp [hz]
      _ ≤ ∑ e : G.edgeSet, (T e - F e)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => sq_nonneg _)
  rw [hten] at hid
  linarith

end PathPrinting.GraphFlow
