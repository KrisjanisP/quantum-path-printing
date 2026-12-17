module

public import PathPrinting.Cuts
public import PathPrinting.Overload

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash SeedWalk
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

abbrev Challenge := (Fin (Q.m+1) × V × V) ⊕ V

def missed (i : ℕ) (x y : V) : Finset (Seed Q.r) := by
  classical
  exact if h : ∃ p : G.Walk x y, p.IsPath ∧ p.length = Q.H i then
    misses (Q.segment h.choose) (Q.bucket i)
  else ∅

def crowded (v : V) : Finset (Seed Q.r) :=
  overload (fun i : Fin Q.m => Q.labels (window Q.route v (Q.H i)))
    (fun i => Q.bucket (i.val+1)) Q.N

/-- Fixed before any random choices. A vertex challenge includes every
nonfinal level, so disabled positions need not be independent of the path. -/
def taboo : Q.Challenge → Finset (Seed Q.r)
  | .inl (i,x,y) => Q.missed i x y
  | .inr v => Q.crowded v

def offenders (σ : Q.Seeds) (a : Q.Challenge) : Finset (Fin Q.L) :=
  Finset.univ.filter fun j => σ j ∈ Q.taboo a

def Good (σ : Q.Seeds) := ∀ a, 2 * (Q.offenders σ a).card < Q.L

lemma missed_eq (hQ : Q.Valid) {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (i : ℕ) (hl : p.length = Q.H i) :
    Q.missed i x y = misses (Q.segment p) (Q.bucket i) := by
  classical
  have h : ∃ p : G.Walk x y, p.IsPath ∧ p.length = Q.H i := ⟨p,hp,hl⟩
  have he : h.choose = p := Subtype.mk.inj
    (hQ.forest.subsingleton_path x y |>.elim ⟨_,h.choose_spec.1⟩ ⟨p,hp⟩)
  rw [missed,dite_eq_left h,he]

lemma crowded_of_disabled (hQ : Q.Valid) (σ : Q.Seeds)
    {x y : V} (p : G.Walk x y) (hp : p.IsSubwalk Q.route)
    (i : ℕ) (hi : i < Q.m) (hl : p.length ≤ Q.H i)
    (v : V) (hv : v ∈ p.support) (j : Fin Q.L)
    (hj : (Q.N:ℝ)^16 < hits (Q.segment p) (Q.bucket (i+1)) (σ j)) :
    σ j ∈ Q.crowded v := by
  classical
  have hs : Q.segment p ⊆ Q.labels (window Q.route v (Q.H i)) := by
    apply Finset.map_subset_map.mpr
    intro e he
    exact in_window hQ.forest Q.route hQ.path p hp v hv _ hl e (List.mem_toFinset.mp he)
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨i,hi⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans_le ?_⟩⟩
  exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hs))

lemma missed_density (hQ : Q.Valid) (i : Fin (Q.m+1)) (x y : V) :
    density (Q.missed i x y) ≤ 1 / (Q.N:ℝ)^6 := by
  classical
  have hi := Nat.le_of_lt_succ i.isLt
  have hb : 0 < (Q.N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hQ.base)
  unfold missed
  split
  · rename_i h
    have hpos : (0:ℝ) < Q.h i := by exact_mod_cast Q.h_pos hQ i hi
    have hm : hitMean (Q.segment h.choose) (Q.bucket i) = (Q.N:ℝ)^6 := by
      rw [hitMean,Q.segment_card _ h.choose_spec.1,h.choose_spec.2,Q.rate_eq hQ i hi,H]
      push_cast
      field_simp
    rw [← hm]
    exact miss_fraction_le hQ.bits _ _ (by rw [hm]; positivity)
  · simp [density]

lemma window_mean (hQ : Q.Valid) (i : Fin Q.m) (v : V) :
    hitMean (Q.labels (window Q.route v (Q.H i))) (Q.bucket (i.val+1)) ≤ 2*(Q.N:ℝ)^7 := by
  have hpos : (0:ℝ) < Q.h (i.val+1) := by exact_mod_cast Q.h_pos hQ _ i.isLt
  have h : (window Q.route v (Q.H i)).card ≤ 2 * Q.N^7 * Q.h (i.val+1) :=
    (window_card _ _ _).trans (by
      unfold H
      apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (Q.N^6) (hQ.descent i i.isLt))).trans
      exact le_of_eq (by ring))
  rw [hitMean,labels,Finset.card_map,Q.rate_eq hQ _ i.isLt,← mul_div_assoc,mul_one,
    div_le_iff₀ hpos]
  exact_mod_cast h

theorem density_le (hQ : Q.Valid) (a : Q.Challenge) :
    density (Q.taboo a) ≤ 1 / (Q.N:ℝ)^6 := by
  rcases a with ⟨i,x,y⟩ | v
  · exact Q.missed_density hQ i x y
  · exact overload_bound hQ.bits _ _ _ (lt_of_lt_of_le (by decide : 0 < 2) hQ.base)
      hQ.depth (fun i => Q.window_mean hQ i v)

end PathPrinting.Forest.CutPlan
