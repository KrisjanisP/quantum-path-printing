module

public import PathPrinting.Intervals
public import PathPrinting.Meetings

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

def stepEdge (p : G.Walk x y) (i : ℕ) := s(p.getVert i, p.getVert (i+1))

/-- Orientation and time of a shared step are determined by distance from x. -/
lemma same_step (p q : G.Walk x y) (hp : p.length = G.dist x y)
    (hq : q.length = G.dist x y) {i j : ℕ} (hi : i < p.length) (hj : j < q.length)
    (he : stepEdge p i = stepEdge q j) :
    i = j ∧ p.getVert i = q.getVert j ∧ p.getVert (i+1) = q.getVert (j+1) := by
  have h₁ := prefix_dist p hp hi.le
  have h₂ := prefix_dist p hp (i := i+1) hi
  have h₃ := prefix_dist q hq hj.le
  have h₄ := prefix_dist q hq (i := j+1) hj
  rcases (Sym2.mk_eq_mk_iff (p := (p.getVert i, p.getVert (i+1)))
    (q := (q.getVert j, q.getVert (j+1)))).mp he with h | h
  · have hl : p.getVert i = q.getVert j := congrArg Prod.fst h
    rw [hl] at h₁
    exact ⟨by omega, hl, congrArg Prod.snd h⟩
  · have hl : p.getVert i = q.getVert (j+1) := congrArg Prod.fst h
    have hr : p.getVert (i+1) = q.getVert j := congrArg Prod.snd h
    rw [hl] at h₁
    rw [hr] at h₂
    omega

lemma detour_disjoint (p q : G.Walk x y) (hp : p.length = G.dist x y)
    (hq : q.length = G.dist x y) {l r : ℕ} (hlr : l+1 < r) (hr : r ≤ q.length)
    (hint : ∀ i, l < i → i < r → p.getVert i ≠ q.getVert i)
    (d : G.Walk (q.getVert l) (q.getVert r)) (hd : d.IsSubwalk q) (hl : d.length = r-l) :
    p.edges.Disjoint d.edges := by
  apply List.disjoint_left.mpr
  intro e hep hed
  obtain ⟨i,hi,hei⟩ := edge_index p hep
  obtain ⟨j,hj,hej⟩ := edge_index d hed
  have h := fun k hk => segment_vertex q hq (by omega : l ≤ r) hr d hd rfl rfl (k := k) hk
  rw [h j hj.le, h (j+1) hj, ← Nat.add_assoc] at hej
  obtain ⟨rfl', h₁, h₂⟩ := same_step p q hp hq hi (show l+j < q.length by omega) (hei.trans hej.symm)
  subst i
  by_cases hj0 : j = 0
  · exact hint _ (by omega) (by omega) h₂
  · exact hint _ (by omega) (by omega) h₁

private lemma value_sym2 {a b u v : V} (f : V → ℝ)
    (he : s(a,b) = s(u,v)) (h : f a = f b) : f u = f v := by
  rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u,v))).mp he with h' | h'
  · have : a = u ∧ b = v := ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
    simpa [this.1, this.2] using h
  · have : a = v ∧ b = u := ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
    simpa [this.1, this.2] using h.symm

/-- The two adjacent steps are the only possible boundary of the level
containing t, even after the mark has been restored. -/
private lemma cut_level (q : G.Walk x y) (hq : q.length = G.dist x y)
    {l t r : ℕ} (hlt : l < t) (htr : t < r) (hr : r ≤ q.length)
    (d : G.Walk (q.getVert l) (q.getVert r)) (hd : d.IsSubwalk q) (hlen : d.length = r-l)
    (f : V → ℝ) (hf : ∀ i, i ≤ d.length → f (d.getVert i) = (i:ℝ))
    (hrest : ∀ ⦃u v⦄, G.Adj u v → s(u,v) ∉ d.edges →
      f u = f v ∨ (f u ≠ ((t-l:ℕ):ℝ) ∧ f v ≠ ((t-l:ℕ):ℝ))) :
    ∃ g : V → ℝ, g (q.getVert t) = 1 ∧
      (∀ j, j ≤ q.length → j ≠ t → g (q.getVert j) = 0) ∧
      (∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ stepEdge q (t-1) →
        s(u,v) ≠ stepEdge q t → g u = g v) := by
  let g (v : V) := if f v = ((t-l:ℕ):ℝ) then (1:ℝ) else 0
  have hdv := fun i hi => segment_vertex q hq (by omega : l ≤ r) hr d hd rfl rfl (k := i) hi
  have hg (i : ℕ) (hi : i ≤ d.length) : g (q.getVert (l+i)) = if l+i = t then 1 else 0 := by
    rw [← hdv i hi]
    simp only [g, hf i hi, Nat.cast_inj, show i = t-l ↔ l+i = t by omega]
  have hgt (i : ℕ) (hi : l ≤ i) (hi' : i ≤ r) :
      g (q.getVert i) = if i = t then 1 else 0 := by
    simpa only [Nat.add_sub_of_le hi] using hg (i-l) (by omega)
  have hflat : ∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ stepEdge q (t-1) →
      s(u,v) ≠ stepEdge q t → g u = g v := by
    intro u v hadj hleft hright
    by_cases h : s(u,v) ∈ d.edges
    · obtain ⟨i, hi, he⟩ := edge_index d h
      rw [hdv i hi.le, hdv (i+1) hi, ← Nat.add_assoc] at he
      have hne : l+i ≠ t := fun ht => hright (by rw [← ht]; exact he.symm)
      have hne' : l+i+1 ≠ t := fun ht => hleft (by rw [← ht, Nat.add_sub_cancel]; exact he.symm)
      apply value_sym2 g he
      simp [hgt (l+i) (by omega) (by omega), hgt (l+i+1) (by omega) (by omega), hne, hne']
    · rcases hrest hadj h with h | ⟨h₁,h₂⟩
      · simp [g,h]
      · simp [g,h₁,h₂]
  have hstep (i : ℕ) (hi : i < q.length) (h₁ : i ≠ t-1) (h₂ : i ≠ t) :
      g (q.getVert i) = g (q.getVert (i+1)) :=
    hflat (q.adj_getVert_succ hi)
      (fun he => h₁ (same_step q q hq hq hi (by omega : t-1 < q.length) he).1)
      (fun he => h₂ (same_step q q hq hq hi (by omega : t < q.length) he).1)
  refine ⟨g, by simp [hgt t hlt.le htr.le], ?_, hflat⟩
  intro j hj hjt
  rcases lt_or_gt_of_ne hjt with h | h
  · have hx := segment_constant (fun i => g (q.getVert i)) (by omega : j ≤ t-1)
      (fun k _ _ => hstep k (by omega) (by omega) (by omega))
    exact hx.trans (by rw [hgt _ (by omega) (by omega), ite_eq_right (by omega)])
  · have hx := segment_constant (fun i => g (q.getVert i)) (by omega : t+1 ≤ j)
      (fun k _ _ => hstep k (by omega) (by omega) (by omega))
    exact hx.symm.trans (by rw [hgt _ (by omega) (by omega), ite_eq_right (by omega)])

variable [Fintype V]

/-- At any genuinely new internal vertex of a second optimum, a voltage
separates that vertex from all other vertices of the optimum using only
its two adjacent steps. -/
theorem wire_cut (p q : G.Walk x y) (hp : p.length = G.dist x y)
    (hq : q.length = G.dist x y) {β : ℝ} (hβ : 0 < β) (H : DeletionCount p β)
    {t : ℕ} (ht : t < q.length) (hne : p.getVert t ≠ q.getVert t) :
    ∃ g : V → ℝ, g (q.getVert t) = 1 ∧
      (∀ j, j ≤ q.length → j ≠ t → g (q.getVert j) = 0) ∧
      (∀ ⦃u v⦄, G.Adj u v → s(u,v) ≠ stepEdge q (t-1) →
        s(u,v) ≠ stepEdge q t → g u = g v) := by
  classical
  obtain ⟨l,r,hlt,htr,hr,hl',hr',hint⟩ := meetings p q (hp.trans hq.symm) ht
  have hlt' : l < t := lt_of_le_of_ne hlt (by intro h; subst t; contradiction)
  obtain ⟨d,hd,hdl⟩ := segment_exists q (by omega : l ≤ r) hr
  obtain ⟨w,hw,hwl⟩ := segment_exists p (by omega : l ≤ r) (by omega)
  obtain ⟨s,hs,hm⟩ := H w hw (by omega)
  have hpos : 0 < (costlyEdges w).card := by
    have h := (mul_pos hβ hs.1).trans_le hm
    exact_mod_cast h
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hpos
  obtain ⟨hkw,hkr⟩ := (Finset.mem_filter.mp hk).2
  have hdis := List.disjoint_left.mp (detour_disjoint p q hp hq (by omega : l+1 < r)
    hr hint d hd hdl)
  have hkd : k.val ∉ d.edges := hdis (hw.edges_subset hkw)
  rw [hwl,hl',hr',← hdl] at hkr
  obtain ⟨f,hfa,hfb,hpath,hflat⟩ := tied_detour_rigidity G d
    (Walk.isPath_of_isSubwalk hd (q.isPath_of_length_eq_dist hq)) (by omega) k hkd hkr
  apply cut_level q hq hlt' htr hr d hd hdl f
  · intro i hi
    have h := hpath (d.take i) (d.isSubwalk_take i)
    simpa [hfa, Nat.min_eq_left hi] using h
  · obtain ⟨u,v,he,hu,hv⟩ := restored_mark w (Walk.isPath_of_isSubwalk hw
      (p.isPath_of_length_eq_dist hp)) k hkw f (fun a b hab hk' =>
        hflat (w.adj_of_mem_edges hab) hk' (hdis (hw.edges_subset hab)))
    rw [hl',hfa] at hu
    rw [hr',hfb] at hv
    have hu' : f u ≠ ((t-l:ℕ):ℝ) := by rw [hu]; exact_mod_cast (by omega : 0 ≠ t-l)
    have hv' : f v ≠ ((t-l:ℕ):ℝ) := by rw [hv]; exact_mod_cast (by omega : d.length ≠ t-l)
    intro a b hab hd'
    by_cases h : s(a,b) = k.val
    · right
      rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u,v))).mp (h.trans he) with h' | h'
      · have : a = u ∧ b = v := ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
        rw [this.1,this.2]; exact ⟨hu',hv'⟩
      · have : a = v ∧ b = u := ⟨congrArg Prod.fst h',congrArg Prod.snd h'⟩
        rw [this.1,this.2]; exact ⟨hv',hu'⟩
    · exact Or.inl (hflat hab h hd')

end PathPrinting.GraphFlow
