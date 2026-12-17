module

public import PathPrinting.TreeCover
public import PathPrinting.TreeBill

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Paid Confidence
variable {V X Y : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {L K w B u v M R : ℕ} {a : Deck V} {q : ℝ} {e : V × V}
    {W : Set V → Finset (G.Walk x y)}

/-- Fixed before either seed is drawn, including the witnesses in
blocks the algorithm will not select. -/
def Kit (G : SimpleGraph V) (x y : V) (w L K : ℕ) (W : Set V → Finset (G.Walk x y)) : Prop :=
  ∀ S, Block (core G x y) S → (W S).card ≤ 5*w+3 ∧
    (∀ p ∈ W S, p.IsPath ∧ p.length ≤ (w+1)*(2*(128*L))) ∧
    ∀ D : SimpleGraph V, (∀ p ∈ W S, ∀ e ∈ p.edges, e ∈ D.edgeSet) → Covered G D x y S L K

theorem kit_exists (hw : Bounded (core G x y) w) (hk : (w+1)*(2*(128*L)) ≤ K) :
    ∃ W, Kit G x y w L K W := by
  classical
  suffices hh : ∀ S, ∃ U : Finset (G.Walk x y), Block (core G x y) S →
      U.card ≤ 5*w+3 ∧ (∀ p ∈ U, p.IsPath ∧ p.length ≤ (w+1)*(2*(128*L))) ∧
      ∀ D : SimpleGraph V, (∀ p ∈ U, ∀ e ∈ p.edges, e ∈ D.edgeSet) → Covered G D x y S L K from
    ⟨fun S => Classical.choose (hh S),fun S => Classical.choose_spec (hh S)⟩
  intro S
  by_cases hs : Block (core G x y) S
  · obtain ⟨_,_,h⟩ := hs.passage
    obtain ⟨W,hW,hn,hl,hr⟩ := coverage hw h hk
    rw [Set.ncard_eq_toFinset_card W hW] at hn
    exact ⟨hW.toFinset,fun _ => ⟨hn,fun _ hp => hl _ (hW.mem_toFinset.mp hp),
      fun D hd => hr D (fun _ hp => hd _ (hW.mem_toFinset.mpr hp))⟩⟩
  · exact ⟨∅,fun h => (hs h).elim⟩

variable [DecidableEq V]

def Light (W : Set V → Finset (G.Walk x y)) (B : ℕ) (a : Deck V) : Prop :=
  ∀ S, Block (core G x y) S → ∀ p ∈ W S, (missed a p).card ≤ B

/-- Union bound on only the missing edges of the selected block's
witnesses. The edge selecting the block may depend on the old seed. -/
theorem Kit.rescue {s : Paid Y} {fresh : Y → Deck V} (h : Kit G x y w L K W)
    (hl : Light W B a) (he : (core G x y).Adj e.1 e.2)
    (hx : ∀ b, Extends a (fresh b)) (hs : Bound s v) (hq : 0 ≤ q)
    (hm : ∀ f ∈ G.edgeSet, a.limit ≤ a.key f →
      Meets s (fun b => f ∈ ((fresh b).graph G).edgeSet) v q) :
    Meets s (fun b => CoversEdge G ((fresh b).graph G) x y L K e) v (((5*w+3)*B:ℕ)*q) := by
  obtain ⟨S,hs',hu,hv⟩ := edge_block he
  obtain ⟨hn,_,hc⟩ := h S hs'
  let F := (W S).biUnion (missed a)
  have hcard : F.card ≤ (5*w+3)*B :=
    (Finset.card_biUnion_le_card_mul _ _ B (hl S hs')).trans (Nat.mul_le_mul_right _ hn)
  have hgood : ∀ f ∈ F, Meets s (fun b => f ∈ ((fresh b).graph G).edgeSet) v q := by
    intro f hf
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨hf,hk⟩ := missed_spec.mp hp
    exact hm _ (p.edges_subset_edgeSet hf) hk
  apply (all_meet hs F hgood).weaken _ le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hcard) hq)
  intro b hb T ht hu' hv'
  have heq : T = S := ht.unique hs' ⟨_,⟨hu',hu⟩,_,⟨hv',hv⟩,he.ne⟩
  subst T
  apply hc
  intro p hp
  exact repaired (hx b) (fun f hf => hb f (Finset.mem_biUnion.mpr ⟨p,hp,hf⟩))

namespace Roll
variable {r : Roll V X Y} {C : Dial V} {A p α γ ε : ℝ}

def Start (r : Roll V X Y) (G : SimpleGraph V) (x y : V) (a : X) : Prop :=
  Fits ((r.old a).graph G) (r.old a).key r.d r.decode ∧
    FirstRoute ((r.old a).graph G) (r.old a).key x y r.L r.n

/-- Joint boundary theorem. Only unsound orders and bad measurements
are charged on every attempt. Loss of the first path or of a selected
block's witnesses contributes to exhaustion, not to false acceptance. -/
theorem boundaries (h : r.Setup C G x y M R A)
    (hk : Kit G x y r.w r.L r.K W)
    (hu : Bound r.first u) (hv : Bound r.more v)
    (ha : 0 ≤ α) (he : 0 ≤ ε) (hg : 0 ≤ γ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hi : Meets r.first (r.Start G x y) u α)
    (hl : Meets r.first (fun a => Light W B (r.old a)) u ε)
    (hf : miss (seeds r.first r.more) (r.Final G x y R) ≤ γ)
    (hx : ∀ a b, Extends (r.old a) (r.fresh a b))
    (ho : ∀ e ∈ G.edgeSet, Meets r.first (fun a => e ∈ ((r.old a).graph G).edgeSet) u p)
    (hm : ∀ a e, e ∈ G.edgeSet → (r.old a).limit ≤ (r.old a).key e →
      Meets r.more (fun b => e ∈ ((r.fresh a b).graph G).edgeSet) v q) (k : ℕ) :
    Meets (retryNone (r.run C G x y) k) (Trial True (Balanced G x y r.w))
      (k*(u+(v:ℝ)+r.probes*A))
      (k*(α+γ+r.probes*C.P.η)+
        (α+ε+r.J*p+(((5*r.w+3)*B:ℕ):ℝ)*q+γ+r.probes*C.P.η)^k) := by
  have hs : Meets r.first (r.Initial G x y False v 0) u α := by
    apply hi.weaken _ le_rfl le_rfl
    intro a ha
    exact ⟨ha.1,ha.2,False.elim,hv.certain le_rfl (fun _ _ => trivial),
      fun _ _ => hv.certain le_rfl (fun _ _ h => h.elim)⟩
  have ht : Meets r.first (r.Initial G x y True v ((((5*r.w+3)*B:ℕ):ℝ)*q)) u
      (α+ε+r.J*p) := by
    apply ((hi.also hl).also (survive hu hp ho h.near)).weaken _ le_rfl le_rfl
    rintro a ⟨⟨ha,hl⟩,hn⟩
    refine ⟨ha.1,ha.2,fun _ => hn,hv.certain (by positivity) (fun _ _ => trivial),?_⟩
    intro e he
    exact (hk.rescue hl he (hx a) hv hq (hm a)).weaken (fun _ h _ => h) le_rfl le_rfl
  simpa only [add_zero] using retries h ha le_rfl hg (by positivity) (by positivity)
    (Nat.cast_nonneg u) (Nat.cast_nonneg v) hs ht hf k

end Roll
end PathPrinting.Blocks.Kruskal
