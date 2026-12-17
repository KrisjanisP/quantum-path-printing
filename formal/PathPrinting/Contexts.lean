module

public import PathPrinting.Anchor
public import PathPrinting.Regions
public import PathPrinting.Inside

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash SeedWalk
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)

abbrev Request := Fin (Q.m+1) × V × V × V

theorem request_bound (hQ : Q.Valid) (hn : Q.N ≤ Fintype.card V) :
    Fintype.card Q.Request ≤ (Fintype.card V)^6 := by
  have h := hQ.depth.trans (Nat.pow_le_pow_left hn 3)
  have hp : 1 ≤ (Fintype.card V)^3 := Nat.one_le_pow _ _ (by have := hQ.base; omega)
  have hm : Q.m+1 ≤ (Fintype.card V)^3 := by omega
  rw [show (Fintype.card V)^6 = (Fintype.card V)^3 *
    (Fintype.card V * (Fintype.card V * Fintype.card V)) by ring]
  simpa only [Request,Fintype.card_prod,Fintype.card_fin] using
    (Nat.mul_le_mul_right (Fintype.card V * (Fintype.card V * Fintype.card V)) hm)

variable {r L : ℕ} (σ : Q.Seeds) (f : V ↪ Bits r) (c : V → ℕ)

def context (a : Q.Request) : Direction r :=
  region f c (Q.graph σ a.2.1 a.1) a.2.1 a.2.2.1 a.2.2.2

/-- This event covers any checkpoint level and any candidate exit,
including an absent exit encoded by a diagonal pair. -/
def Tagged (τ : Fin L → Seed r) : Prop :=
  ∀ i ≤ Q.m, ∀ x u v, (region f c (Q.graph σ x i) x u v).Works τ

lemma tag_failure (hQ : Q.Valid) (hn : Q.N ≤ Fintype.card V)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (hsize : 17 ≤ Nat.clog 2 (Fintype.card V)) (a : ℕ)
    {u z : ℕ} (e : Torus u ≃ Seed (Direction.width (Fintype.card V)) × Bits z) :
    let b := Direction.confidence (Fintype.card V) a
    chance {w : Coins u 1 (trials b) | ¬ Q.Tagged σ f c (seeds e w)} ≤
      1/(Fintype.card V:ℝ)^a := by
  let b := Direction.confidence (Fintype.card V) a
  have hv : ∀ x, (Q.context σ f c x).Valid := fun _ => region_valid _ _ hc hw hsize _ _ _ _
  have h := (Direction.tag_family _ hv e b).trans
    (Direction.enough _ a hsize (Q.request_bound hQ hn))
  have hsub : {w : Coins u 1 (trials b) | ¬ Q.Tagged σ f c (seeds e w)} ⊆
      {w | ∃ x, ¬ (Q.context σ f c x).Works (seeds e w)} := by
    intro w hbad
    by_contra hn
    apply hbad
    intro i hi x u v
    exact by_contra fun hfail => hn ⟨(⟨i,Nat.lt_succ_of_le hi⟩,x,u,v),hfail⟩
  let _ : MeasurableSpace (Coins u 1 (trials b)) := ⊤
  exact (MeasureTheory.measureReal_mono hsub).trans h

theorem anchor_valid (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ)
    (x : V) (hx : x ∈ Q.route.support) (i : ℕ) (hi : i ≤ Q.m)
    (A : Search (Q.graph σ x i))
    (hc : ∀ v, 1 ≤ A.c v) (hw : ∑ v, A.c v ≤ 2*(Fintype.card V)^2)
    (hports : ∀ v, ports G v ≤ A.c v) (hb : Q.H i ≤ A.H)
    (hk : 5 + A.b + Nat.clog 2 (Fintype.card V) ≤ A.K) : A.Valid := by
  obtain ⟨_,_,_,_,hp,_⟩ := Q.realized hQ σ hr x hx i hi
  exact Q.inside_mass hQ hs hp A hc hw hports hb hk

end PathPrinting.Forest.CutPlan
