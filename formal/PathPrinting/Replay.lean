module

public import PathPrinting.GraphTag
public import PathPrinting.Boundary
public import PathPrinting.TagCodec
public import PathPrinting.Query

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Direction
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G K J D : SimpleGraph V} {x t u v : V}
  {r L : ℕ} (f : V ↪ Bits r)

def unrank (out : Option ℕ) : Option V := by
  classical
  exact if h : ∃ z, out = some (byRank f z).val then some h.choose else none

theorem unrank_some (z : V) : unrank f (some (byRank f z).val) = some z := by
  have h : ∃ y, some (byRank f z).val = some (byRank f y).val := ⟨z,rfl⟩
  rw [unrank,dite_eq_left h]
  exact congrArg some (f.injective ((ranks r).injective
    (Fin.ext (Option.some.inj h.choose_spec).symm)))

def TagLookup (K : SimpleGraph V) (c : V → ℕ) (τ : Fin L → Seed r)
    (a : Code r L) (y : V) (out : Option ℕ) : Prop :=
  LabelResult (byRank f)
    (fun w => (bucketAt f c (τ a.pos) a.exponent w).val = a.index ∧ K.Reachable y w) out

/-- A tag search uses only the checkpoint graph, even if the terminal
is outside it. All deeper first-exit calls agree with the true route. -/
theorem replay_tag (hG : G.IsAcyclic) (hK : K ≤ G) (hJ : J ≤ K)
    (h : ExitAt G J x t u v) (c : V → ℕ) (τ : Fin L → Seed r)
    {j : Fin (r+1)} {d U B : ℕ} (a : Code r L)
    (ha : (region f c K x u v).Certified τ j d U B a) :
    (∀ tail, load r L (store a ++ tail) = some (a,tail)) ∧
    ∃ z ∈ far K x u v, ∀ y, J.Reachable x y →
      K.Reachable y z ∧
      (∀ out, TagLookup f K c τ a y out → unrank f out = some z) ∧
      ∀ (p : K.Walk y z), p.IsPath → ∀ (q : G.Walk y t), q.IsPath →
        scan (outside J) p = some (u,v) ∧
        ∀ D ≤ J, scan (outside D) p = scan (outside D) q := by
  obtain ⟨z,hz,hread⟩ := graph_decode f c K x u v τ a ha
  have hfar := (far_of_member K x u v z hz).2.2
  have hz' : (G.deleteEdges {s(u,v)}).Reachable v z :=
    hfar.mono (by intro a b hab; exact ⟨hK hab.1,hab.2⟩)
  refine ⟨load_store a ha.2.1,z,hz,?_⟩
  intro y hy
  have hy' := hy.mono hJ
  refine ⟨hy'.symm.trans ((mem_zone _ _ _).mp (far_sub _ _ _ _ hz)),?_,?_⟩
  · intro out hout
    rw [hread y hy' out hout,unrank_some]
  intro p hp q hq
  have hscan (D : SimpleGraph V) (hd : D ≤ J) :
      scan (outside D) p = scan (outside D) q := by
    rw [← scan_lift hK]
    exact scan_toward hG (hJ.trans hK) h hy hz' _ (h.catches hd) _ (hp.mapLe hK) q hq
  exact ⟨(hscan J le_rfl).trans ((scan_exit hG (hJ.trans hK) q hq).mpr (h.move hy)),hscan⟩

namespace Search
open Schedule MeasureTheory

variable (A : Search K)

/-- The checkpoint query from a moved pin. The lookup and the first-edge
measurement use only the saved code and the filtered graphs; q is used
solely to specify the answer. -/
def Replays (G J D : SimpleGraph V) (x t : V) (τ : Fin L → Seed r)
    (a : Code r L) (n k : ℕ) (e : A.Observations k) (ω : A.Samples) : Prop :=
  A.OnTime n k e ω ∧
    ∀ y, J.Reachable x y → ∀ out, TagLookup f K A.c τ a y out →
      ∀ q : G.Walk y t, q.IsPath →
        ∃ i : A.Clock, (unrank f out).bind (A.run e ω y) = some (i,scan (outside D) q)

theorem replay_failure [MeasurableSpace (Option K.edgeSet)]
    [MeasurableSingletonClass (Option K.edgeSet)]
    (hG : G.IsAcyclic) (hK : K ≤ G) (hJ : J ≤ K) (hD : D ≤ J)
    (h : ExitAt G J x t u v) (hA : A.Valid) (hx : K.Reachable A.root x)
    (hP : A.P = outside D) (τ : Fin L → Seed r) {j : Fin (r+1)} {d U B : ℕ}
    (a : Code r L) (ha : (region f A.c K x u v).Certified τ j d U B a)
    (δ : ℝ) (hδ : 0 < δ) :
    let k := A.freshDraws δ
    let n := A.freshTrials δ
    (A.freshLaw k).real {w | ¬ A.Replays f G J D x t τ a n k
      (Confidence.estimate n w.1) w.2} ≤ δ := by
  classical
  obtain ⟨_,z,_,hz⟩ := replay_tag f hG hK hJ h A.c τ a ha
  apply (measureReal_mono ?_).trans (A.first_edge hA δ hδ).2.2
  intro w hbad hwin
  apply hbad
  refine ⟨hwin,?_⟩
  intro y hy out hout q hq
  obtain ⟨⟨p⟩,hread,hscan⟩ := hz y hy
  obtain ⟨i,_,_,_,hrun⟩ := hwin.1
  refine ⟨i,?_⟩
  rw [hread out hout,Option.bind_some,hrun p.bypass p.bypass_isPath
    (hx.trans (hy.mono hJ)),hP,(hscan _ p.bypass_isPath q hq).2 D hD]

end Search
end PathPrinting.Forest
