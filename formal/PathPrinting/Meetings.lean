module

public import PathPrinting.Detour

@[expose] public section
noncomputable section
namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- Every step of another optimum lies between consecutive meetings. -/
theorem meetings (p q : G.Walk x y) (hlen : p.length = q.length)
    {t : ℕ} (ht : t < q.length) :
    ∃ l r : ℕ, l ≤ t ∧ t < r ∧ r ≤ q.length ∧
      p.getVert l = q.getVert l ∧ p.getVert r = q.getVert r ∧
      ∀ i, l < i → i < r → p.getVert i ≠ q.getVert i := by
  classical
  let A := (Finset.range (t+1)).filter fun i => p.getVert i = q.getVert i
  let B := (Finset.range (q.length+1)).filter fun i => t < i ∧ p.getVert i = q.getVert i
  have ha : A.Nonempty := ⟨0, by simp [A]⟩
  have hb : B.Nonempty := ⟨q.length, by
    have hp : p.getVert q.length = y := by rw [← hlen]; simp
    simp [B, ht, hp]⟩
  obtain ⟨hl, hpl⟩ := Finset.mem_filter.mp (Finset.max'_mem A ha)
  obtain ⟨hr, htr, hpr⟩ := Finset.mem_filter.mp (Finset.min'_mem B hb)
  have hr' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  refine ⟨_, _, Nat.le_of_lt_succ (Finset.mem_range.mp hl), htr, hr', hpl, hpr, ?_⟩
  intro i hli hir heq
  rcases le_or_gt i t with hi | hi
  · exact hli.not_ge (Finset.le_max' A i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),heq⟩))
  · exact hir.not_ge (Finset.min'_le B i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi,heq⟩))

lemma flat_walk {a b : V} (w : G.Walk a b) (f : V → ℝ)
    (h : ∀ ⦃u v⦄, s(u,v) ∈ w.edges → f u = f v) : f a = f b := by
  induction w with
  | nil => rfl
  | @cons u v z hadj w ih =>
    exact (h (u := u) (v := v) (by simp)).trans (ih (fun _ _ he => h (by simp [he])))

/-- Restoring the old mark can connect only the extreme levels of the
tied detour potential. This is the reason internal level cuts still work. -/
theorem restored_mark {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (k : G.edgeSet) (hk : k.val ∈ p.edges) (f : V → ℝ)
    (hflat : ∀ ⦃u v⦄, s(u,v) ∈ p.edges → s(u,v) ≠ k.val → f u = f v) :
    ∃ u v, k.val = s(u,v) ∧ f u = f a ∧ f v = f b := by
  classical
  obtain ⟨u,v,l,h,r,hs,hk'⟩ := split_edge p k hk
  have hn := hp.isTrail.edges_nodup
  rw [hs, Walk.edges_append, Walk.edges_cons] at hn
  have hnl : s(u,v) ∉ l.edges :=
    fun hmem => (List.nodup_append.mp hn).2.2 _ hmem _ (List.mem_cons_self ..) rfl
  have hnr : s(u,v) ∉ r.edges := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  refine ⟨u,v,hk', (flat_walk l f ?_).symm, flat_walk r f ?_⟩
  · intro c d hcd
    apply hflat
    · rw [hs]; simp [hcd]
    · rw [hk']; exact fun h => hnl (h ▸ hcd)
  · intro c d hcd
    apply hflat
    · rw [hs]; simp [hcd]
    · rw [hk']; exact fun h => hnr (h ▸ hcd)

lemma segment_constant (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → f k = f (k+1)) : f a = f b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    exact (ih fun k hak hkb => h k hak (by omega)).trans (h b hb (by omega))

end PathPrinting.GraphFlow
