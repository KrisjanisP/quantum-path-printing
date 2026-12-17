module

public import PathPrinting.BudgetFront

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Locality SimpleGraph GraphFlow

private theorem ordered_length {n : ℕ} (J : List (Span n)) (i k : ℕ)
    (ho : J.Pairwise (fun a b => a.right ≤ b.left))
    (hi : ∀ I ∈ J, i ≤ I.left ∧ I.right ≤ i+k) :
    (J.map Span.len).sum ≤ k := by
  induction J generalizing i k with
  | nil => simp
  | cons I J ih =>
    have hp := List.pairwise_cons.mp ho
    have hI := hi I (by simp)
    have ht : ∀ K ∈ J, I.right ≤ K.left ∧ K.right ≤ I.right + (i+k-I.right) := by
      intro K hK
      have hK' := hi K (by simp [hK])
      exact ⟨hp.1 K hK, by omega⟩
    have hs := ih I.right (i+k-I.right) hp.2 ht
    have hlt := I.lt
    simp only [List.map_cons, List.sum_cons]
    change (I.right - I.left) + (J.map Span.len).sum ≤ k
    omega

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p o : G.Walk s t} {w : D.Walk x y} {a : List (Visit V)}
  {c : V → ℝ} {β γ U η b N θ : ℝ} {X : Fin 10 → ℝ} {Y : Visit V → ℝ}

theorem front_local (h : Room (Fintype.card V) N b U γ η)
    (hP : p.IsPath) (hb : 0 < β) (hp : DeletionCount p β)
    (hg : γ ≤ β/(32+33*β)) (ho : o.length = G.dist s t) (hc : ∀ v, 0 ≤ c v)
    (hd : D ≤ G) (hw : w.length = D.dist x y) (hw' : (w.mapLe hd).IsSubwalk o)
    (hpos : 0 < w.length) (ha : Front D x y a)
    (hx : Readings G c x y w.length U N b X)
    (hy : ∀ z ∈ a, Meter G c z.src z.dst z.width U θ (Y z))
    (ht : 0 < θ) (ht' : θ ≤ 1) (he : 256*U*theta N b 0 ≤ θ) :
    (a.map Y).sum ≤ Real.sqrt (256*U*overlap (Fintype.card V) U (θ/16) γ) * X 0 := by
  obtain ⟨q,l,r,_,_,hu,J,hJ⟩ := ha.ambient hd hw ho hw'
  let u := (l.append (q.mapLe hd)).append r
  have hv : u.getVert l.length = x := by
    rw [show u = (l.append (q.mapLe hd)).append r from rfl,Walk.getVert_append',
      Walk.getVert_append']
    simp
  obtain ⟨g,hg',heq⟩ := hJ.transfer Y
  have hm : OnSpans u c U θ J.toFinset g := by
    intro I hI
    obtain ⟨z,hz,⟨hs,ht,he'⟩,hval⟩ := hg' I hI
    rw [hval,he']
    exact (show u.getVert I.left = z.src from hs).symm ▸
      (show u.getVert I.right = z.dst from ht).symm ▸ hy z hz
  have hlen : (∑ I ∈ J.toFinset, (I.len:ℝ)) ≤ w.length := by
    have hh := ordered_length J l.length w.length hJ.order hJ.inside
    rw [← List.sum_toFinset _ hJ.nodup] at hh
    exact_mod_cast hh
  obtain ⟨f,hf⟩ := optimum_profiles p hP hb hp h.gamma hg u hu h.reach
    (by positivity : 0 < θ/16) (by linarith : θ/16 ≤ 1)
  have hs := hm.localized h.reach hc ht hf hJ.separate (hx 0) hpos
    (by norm_num : (0:ℝ) < 1) (hJ.pins hv) (by simpa using he) (by simpa using hlen)
  have hnon : 0 ≤ ∑ I ∈ J.toFinset, g I :=
    Finset.sum_nonneg fun I hI => (hm I hI).positive.le
  have hsq : (∑ I ∈ J.toFinset, g I) ≤
      Real.sqrt (256*U*overlap (Fintype.card V) U (θ/16) γ) * X 0 := by
    apply (sq_le_sq₀ hnon (mul_nonneg (Real.sqrt_nonneg _) (hx 0).positive.le)).mp
    have hc' : 0 ≤ 256*U*overlap (Fintype.card V) U (θ/16) γ := by
      have hu' : 0 ≤ U := (zero_lt_one.trans_le h.reach).le
      unfold overlap
      positivity
    simpa [mul_pow, Real.sq_sqrt hc'] using hs
  rw [List.sum_toFinset _ hJ.nodup, heq] at hsq
  exact hsq

end PathPrinting.Electrical.Ten
