module

public import PathPrinting.Retained
public import PathPrinting.RouteOrder
public import PathPrinting.GraphTag
public import PathPrinting.Contexts
public import PathPrinting.Skip

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G K J D : SimpleGraph V} {s t x y : V}

/-- Ground truth for an exit, including a diagonal for the last piece. -/
def ExitPair (G J : SimpleGraph V) (x t : V) (e : V × V) : Prop :=
  ∃ q : G.Walk x t, q.IsPath ∧ (scan (outside J) q).getD (x,x) = e

theorem forward_contains (hG : G.IsAcyclic) (hK : K ≤ G) (hJ : J ≤ K) (hD : D ≤ K)
    (hxy : K.Reachable x y) (hd : Disjoint (zone J x) (zone D y)) (ho : Before G x y t)
    (e : V × V) (he : ExitPair G J x t e) : zone D y ⊆ far K x e.1 e.2 := by
  classical
  obtain ⟨l,r,hp⟩ := ho
  obtain ⟨q,hq,rfl⟩ := he
  have eq : q = l.append r :=
    Subtype.mk.inj (hG.subsingleton_path x t |>.elim ⟨q,hq⟩ ⟨_,hp⟩)
  have hl := (Walk.isPath_append _ _).mp hp |>.1
  have sep (z : V) (hj : J.Reachable x z) : ¬ D.Reachable y z :=
    fun h => Finset.disjoint_left.mp hd ((mem_zone _ _ _).mpr hj) ((mem_zone _ _ _).mpr h)
  cases hscan : scan (outside J) l with
  | none =>
    exact (sep y ((scan_inside hG (hJ.trans hK) l hl).mp hscan) Reachable.rfl).elim
  | some a =>
    obtain ⟨u,v⟩ := a
    have h := exit_of_scan hG (hJ.trans hK) l hl hscan
    have hu := h.near.mono hJ
    have hv : K.Adj u v := (mem_edgeSet K).mp
      (retains_edge hG hK l hl hxy (scan_mem _ _ hscan))
    have hy := retained_delete hG hK _ ((hu.trans hv.reachable).symm.trans hxy) h.beyond
    have hn := sep u h.near
    simp only [eq,scan_append,hscan,Option.some_or,Option.getD_some,far,ite_eq_left (And.intro hu hv)]
    intro z hz
    exact (mem_zone _ _ _).mpr
      (hy.trans (avoid_near hD hn ((mem_zone _ _ _).mp hz)))

variable {r L : ℕ} (f : V ↪ Bits r) (c : V → ℕ) (τ : Fin L → Seed r)

/-- An actual failed attempt, allowing different admissible estimates
and measurement replies at every node. -/
def Missed (K J : SimpleGraph V) (x : V) (e : V × V) : Prop :=
  ∃ (U D : ℕ) (R : Fin L → Replies),
    (∑ z ∈ zone K x, c z) ≤ U ∧ U ≤ 1024*(∑ z ∈ zone K x, c z) ∧
    (∑ z ∈ zone J x, c z) ≤ D ∧ D ≤ 1024*(∑ z ∈ zone J x, c z) ∧
    (∀ i, GraphReplies f c K x e.1 e.2 (τ i) (widthExp r (64*U)) (R i)) ∧
    encode (widthExp r (64*U)) U D R = none

lemma missed_lt (hc : ∀ z, 1 ≤ c z) (hJ : J ≤ K) (e : V × V)
    (hw : (region f c K x e.1 e.2).Works τ) (hm : Missed f c τ K J x e) :
    (∑ z ∈ far K x e.1 e.2, c z) * (∑ z ∈ zone K x, c z) < (∑ z ∈ zone J x, c z)^2 := by
  obtain ⟨U,D,R,hU,hU',hD,hD',hr,hn⟩ := hm
  have h := graph_encode f c K x e.1 e.2 τ hw J hJ hc U D hU hU' hD hD' R hr
  simpa only [hn] using h

def Omitted (K J : SimpleGraph V) (x : V) (e : V × V) : Prop :=
  ¬ K.Adj e.1 e.2 ∨ Missed f c τ K J x e

lemma omitted_lt (hc : ∀ z, 1 ≤ c z) (hJ : J ≤ K) (e : V × V)
    (hw : (region f c K x e.1 e.2).Works τ) (hm : Omitted f c τ K J x e) :
    (∑ z ∈ far K x e.1 e.2, c z) * (∑ z ∈ zone K x, c z) < (∑ z ∈ zone J x, c z)^2 := by
  classical
  rcases hm with hn | hm
  · have hp : 0 < ∑ z ∈ zone J x, c z := by
      have h := Finset.single_le_sum (f := c) (s := zone J x)
        (fun _ _ => Nat.zero_le _) ((mem_zone _ _ _).mpr Reachable.rfl)
      have := hc x
      omega
    simp [far, hn]
    exact pow_pos hp _
  · exact missed_lt f c τ hc hJ e hw hm

/-- A family of omitted exits, indexed independently of their pins. -/
theorem skipped_family {I : Type} (hG : G.IsAcyclic) (hK : K ≤ G)
    (p : G.Walk s t) (hp : p.IsPath) (hc : ∀ z, 1 ≤ c z) (a : V)
    (S : Finset I) (pin : I → V) (J : I → SimpleGraph V) (e : I → V × V)
    (hJ : ∀ x ∈ S, J x ≤ K) (hin : ∀ x ∈ S, K.Reachable a (pin x))
    (hr : ∀ x ∈ S, pin x ∈ p.support)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (zone (J x) (pin x)) (zone (J y) (pin y)))
    (he : ∀ x ∈ S, ExitPair G (J x) (pin x) t (e x))
    (hw : ∀ x ∈ S, (region f c K (pin x) (e x).1 (e x).2).Works τ)
    (hm : ∀ x ∈ S, Omitted f c τ K (J x) (pin x) (e x)) :
    S.card ≤ 2 + Nat.log 2 (Nat.log 2 (∑ z ∈ zone K a, c z)) := by
  classical
  apply skip_finset S (zone K a) (fun x => zone (J x) (pin x))
    (fun x => far K (pin x) (e x).1 (e x).2) c (fun z _ => hc z) _ _ hsep
  · intro x hx
    rw [zone_congr (hin x hx)]
    exact omitted_lt f c τ hc (hJ x hx) _ (hw x hx) (hm x hx)
  · intro x hx y hy hne
    have hxy := (hin x hx).symm.trans (hin y hy)
    rcases before_total p hp (hr x hx) (hr y hy) with h | h
    · exact .inr (forward_contains hG hK (hJ x hx) (hJ y hy) hxy
        (hsep x hx y hy hne) h _ (he x hx))
    · exact .inl (forward_contains hG hK (hJ y hy) (hJ x hx) hxy.symm
        (hsep y hy x hx hne.symm) h _ (he y hy))
  · exact fun x _ => ⟨pin x,(mem_zone _ _ _).mpr Reachable.rfl⟩
  · intro x hx z hz
    exact (mem_zone _ _ _).mpr ((hin x hx).trans (((mem_zone _ _ _).mp hz).mono (hJ x hx)))

/-- One representative per skipped component on a level. The checkpoint
is fixed, but earlier disabling decisions below it may be different. -/
theorem skipped_level (hG : G.IsAcyclic) (hK : K ≤ G) (p : G.Walk s t) (hp : p.IsPath)
    (hc : ∀ z, 1 ≤ c z) (a : V) (S : Finset V) (J : V → SimpleGraph V) (e : V → V × V)
    (hJ : ∀ x ∈ S, J x ≤ K) (hin : ∀ x ∈ S, K.Reachable a x)
    (hr : ∀ x ∈ S, x ∈ p.support)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (zone (J x) x) (zone (J y) y))
    (he : ∀ x ∈ S, ExitPair G (J x) x t (e x))
    (hw : ∀ x ∈ S, (region f c K x (e x).1 (e x).2).Works τ)
    (hm : ∀ x ∈ S, Missed f c τ K (J x) x (e x)) :
    S.card ≤ 2 + Nat.log 2 (Nat.log 2 (∑ z ∈ zone K a, c z)) := by
  exact skipped_family f c τ hG hK p hp hc a S id J e hJ hin hr hsep he hw
    (fun x hx => .inr (hm x hx))

namespace CutPlan
variable (Q : CutPlan G)

omit [Fintype V] in
lemma graph_eq (σ : Q.Seeds) (i : ℕ) (h : (Q.graph σ x i).Reachable x y) :
    Q.graph σ x i = Q.graph σ y i := congrArg G.deleteEdges (congrArg State.removed
      (Q.state_eq σ i h))

lemma separate (σ : Q.Seeds) (k : ℕ) (h : ¬ (Q.graph σ x k).Reachable x y) :
    Disjoint (zone (Q.graph σ x k) x) (zone (Q.graph σ y k) y) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  have hxz := (mem_zone _ _ _).mp hx
  have hyz := (mem_zone _ _ _).mp hy
  rw [(Q.graph_eq σ k hyz).trans (Q.graph_eq σ k hxz).symm] at hyz
  exact h (hxz.trans hyz.symm)

theorem skips (hQ : Q.Valid) (σ : Q.Seeds) (ht : Q.Tagged σ f c τ)
    (hc : ∀ z, 1 ≤ c z) (a : V) (i k : ℕ) (hi : i < k) (hk : k ≤ Q.m)
    (S : Finset V) (e : V → V × V)
    (hin : ∀ x ∈ S, (Q.graph σ a i).Reachable a x)
    (hr : ∀ x ∈ S, x ∈ Q.route.support)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ (Q.graph σ x k).Reachable x y)
    (he : ∀ x ∈ S, ExitPair G (Q.graph σ x k) x Q.target (e x))
    (hm : ∀ x ∈ S, Missed f c τ (Q.graph σ a i) (Q.graph σ x k) x (e x)) :
    S.card ≤ 2 + Nat.log 2 (Nat.log 2 (∑ z ∈ zone (Q.graph σ a i) a, c z)) := by
  refine skipped_level f c τ hQ.forest (G.deleteEdges_le _) Q.route hQ.path hc a S
    (fun x => Q.graph σ x k) e ?_ hin hr
    (fun x hx y hy hne => Q.separate σ k (hsep x hx y hy hne)) he ?_ hm
  · intro x hx
    change Q.graph σ x k ≤ Q.graph σ a i
    rw [Q.graph_eq σ i (hin x hx)]
    exact Q.graph_anti σ x hi.le
  · intro x hx
    change (region f c (Q.graph σ a i) x _ _).Works τ
    rw [Q.graph_eq σ i (hin x hx)]
    exact ht i (by omega) x _ _

end CutPlan
end PathPrinting.Forest
