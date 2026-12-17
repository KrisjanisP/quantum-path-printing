module

public import PathPrinting.Enumerate
public import PathPrinting.HitLengths
public import PathPrinting.Restore
public import PathPrinting.Replay

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph
variable {V : Type} {G K : SimpleGraph V} {x y : V}

abbrev Next (V : Type) := V → V → Option (V × V)

def Scans (p : G.Walk x y) (P : Sym2 V → Bool) (next : Next V) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p → next a b = scan P w

theorem Search.scans [Fintype V] (A : Search K) (hG : G.IsAcyclic) (hK : K ≤ G)
    (p : G.Walk x y) (hp : p.IsPath) (hx : K.Reachable A.root x) (hy : K.Reachable x y)
    {k : ℕ} (e : A.Observations k) (ω : A.Samples) (hw : A.Wins e ω) :
    Scans p A.P (fun a b => (A.run e ω a b).bind Prod.snd) := by
  classical
  obtain ⟨i,_,_,_,hrun⟩ := hw
  obtain ⟨q⟩ := hy
  have he : p = q.bypass.mapLe hK :=
    Subtype.mk.inj (hG.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨_,q.bypass_isPath.mapLe _⟩)
  have reach (a : V) (ha : a ∈ p.support) : K.Reachable x a := by
    rw [he,Walk.support_mapLe_eq_support] at ha
    exact Walk.reachable_of_mem_support q.bypass.start_mem_support ha
  intro a b w hsub
  have ha := reach a (hsub.support_subset w.start_mem_support)
  have hb := reach b (hsub.support_subset w.end_mem_support)
  obtain ⟨u⟩ := ha.symm.trans hb
  have hu : w = u.bypass.mapLe hK :=
    Subtype.mk.inj (hG.subsingleton_path a b |>.elim
      ⟨w,Walk.isPath_of_isSubwalk hsub hp⟩ ⟨_,u.bypass_isPath.mapLe _⟩)
  change (A.run e ω a b).bind Prod.snd = _
  rw [hrun u.bypass u.bypass_isPath (hx.trans ha),hu,scan_lift]
  rfl

namespace CutPlan
variable (Q : CutPlan G)

/-- Inactive positions need no first-hit query. The others stop after
the first excess hit, even on a very long interval. -/
def overloaded (x y : V) (D : Finset (Fin Q.L)) (one : Fin Q.L → Next V) :=
  D ∪ Finset.univ.filter fun j => Q.N^16 < countFirst (one j) y (Q.N^16+1) x

def prepare (x y : V) (i : ℕ) (A : Q.Stamps) (one : Fin Q.L → Next V)
    (many : Finset (Fin Q.L) → Next V) : Q.Stamps × ℕ :=
  let D := Q.overloaded x y (Q.marked A i) one
  (Q.mark A i D, 1 + countFirst (many D) y (Q.L*Q.N^16) x)

theorem overloaded_eq (σ : Q.Seeds) (i : ℕ) (D : Finset (Fin Q.L))
    (p : G.Walk x y) (hp : p.IsPath) (one : Fin Q.L → Next V)
    (hone : ∀ j ∉ D, Scans p (Q.singleHit σ (i+1) j) (one j)) :
    Q.overloaded x y D one = Q.disable σ i p D := by
  classical
  ext j
  by_cases hj : j ∈ D
  · simp [overloaded,disable,hj]
  simp only [overloaded,disable,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    countFirst_spec _ _ p (hone j hj),Q.hits_length σ _ _ p hp,lt_min_iff,
    Nat.lt_succ_self]
  norm_cast

/-- On a maximal route interval, the capped searches reproduce both
the new stamp array and the exact number of ordered child pieces. -/
theorem prepare_eq (hQ : Q.Valid) (σ : Q.Seeds) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsSubwalk Q.route)
    (hs : ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧ (Q.graph σ x i).Reachable x z)
    (one : Fin Q.L → Next V) (many : Finset (Fin Q.L) → Next V)
    (hone : ∀ j ∉ (Q.state σ x i).disabled, Scans p (Q.singleHit σ (i+1) j) (one j))
    (hmany : let D := (Q.state σ x (i+1)).disabled
             Scans p (Q.combinedHit σ (i+1) D) (many D)) :
    Q.prepare x y i (Q.stamps σ x i) one many =
      (Q.stamps σ x (i+1),1 + (Q.cutLabels σ i p (Q.state σ x i).disabled).card) ∧
    (Q.prepare x y i (Q.stamps σ x i) one many).2 ≤ 1 + Q.L*Q.N^16 := by
  have hpath := Walk.isPath_of_isSubwalk hp hQ.path
  have hD : (Q.state σ x (i+1)).disabled = Q.disable σ i p (Q.state σ x i).disabled := by
    rw [Q.update_piece hQ σ x i p hp hs]
  have hcard := Q.cutLabels_card σ i p (Q.state σ x i).disabled
  have he : (Q.cutLabels σ i p (Q.state σ x i).disabled).card =
      (p.edges.filter (Q.combinedHit σ (i+1) (Q.state σ x (i+1)).disabled)).length :=
    by rw [hD,Q.cuts_length σ i _ p hpath]
  rw [prepare,Q.marked_stamps σ x le_rfl,Q.overloaded_eq σ i _ p hpath one hone,← hD,
    countFirst_spec _ _ p hmany,← he,min_eq_right hcard]
  exact ⟨rfl,Nat.add_le_add_left hcard _⟩

end CutPlan
end PathPrinting.Forest
