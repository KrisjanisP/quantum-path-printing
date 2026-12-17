module

public import PathPrinting.GraphReplies

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Hash SimpleGraph

variable {V : Type} [Fintype V] {r L : ℕ}
  (f : V ↪ Bits r) (c : V → ℕ) (K : SimpleGraph V) (x u v : V)
  (τ : Fin L → Seed r)

theorem graph_decode {j : Fin (r+1)} {d U D : ℕ} (a : Direction.Code r L)
    (ha : (region f c K x u v).Certified τ j d U D a) :
    ∃ z ∈ far K x u v, ∀ y, K.Reachable x y → ∀ out,
      LabelResult (byRank f)
        (fun w => (bucketAt f c (τ a.pos) a.exponent w).val = a.index ∧
          K.Reachable y w) out → out = some (byRank f z).val := by
  classical
  obtain ⟨q,hq,hdecode⟩ := (region f c K x u v).decode_eq τ j d U D a ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hq
  refine ⟨z,hz,?_⟩
  intro y hy out hout
  have hr := graph_read f c K x u v (τ a.pos) a.exponent hy a.index out hout
  have he := hdecode (fun _ _ _ => out) hr
  simpa [Direction.decode, region, byRank] using he

theorem graph_encode (hw : (region f c K x u v).Works τ)
    (J : SimpleGraph V) (hJ : J ≤ K) (hc : ∀ z, 1 ≤ c z) (U D : ℕ)
    (hU : (∑ z ∈ zone K x, c z) ≤ U)
    (hu : U ≤ 1024*(∑ z ∈ zone K x, c z))
    (hD : (∑ z ∈ zone J x, c z) ≤ D)
    (hd : D ≤ 1024*(∑ z ∈ zone J x, c z))
    (R : Fin L → Direction.Replies)
    (hr : ∀ i, GraphReplies f c K x u v (τ i) (widthExp r (64*U)) (R i)) :
    let d := ∑ z ∈ zone J x, c z
    let j := widthExp r (64*U)
    match Direction.encode j U D R with
    | none => (∑ z ∈ far K x u v, c z) * (∑ z ∈ zone K x, c z) < d^2
    | some a => (region f c K x u v).Certified τ j d U D a := by
  classical
  have hsub : zone J x ⊆ zone K x := by
    intro z hz
    exact mem_zone K x z |>.2 ((mem_zone J x z |>.1 hz).mono hJ)
  have hle : (∑ z ∈ zone J x, c z) ≤ ∑ z ∈ zone K x, c z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hx : x ∈ zone J x := (mem_zone J x x).2 (SimpleGraph.Reachable.rfl)
  have hp : 0 < ∑ z ∈ zone J x, c z :=
    lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 1) (hc x))
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)
  have he : (region f c K x u v).Estimates (∑ z ∈ zone J x, c z) U D := by
    refine ⟨hp, ?_, ?_, ?_, hD, hd⟩
    · simpa only [(region_masses f c K x u v).1] using hle
    · simpa only [(region_masses f c K x u v).1] using hU
    · simpa only [(region_masses f c K x u v).1] using hu
  have hm : ∀ i, (region f c K x u v).Matches (τ i) (widthExp r (64*U)) (R i) :=
    fun i => graph_matches f c K x u v (τ i) _ (R i) (hr i)
  have h := hw _ U D he R hm
  dsimp only
  cases heq : Direction.encode (widthExp r (64*U)) U D R with
  | none =>
    rw [heq] at h
    simpa [(region_masses f c K x u v).1, (region_masses f c K x u v).2] using h
  | some a =>
    rw [heq] at h
    exact h

end PathPrinting.Forest
