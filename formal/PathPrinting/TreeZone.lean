module

public import PathPrinting.KruskalDescent
public import PathPrinting.TreeOrder
public import PathPrinting.CrossVertex

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical

variable {V : Type} {G D : SimpleGraph V} {key : Sym2 V → ℕ} {a b x y z u o : V}
    {L R H M J n : ℕ}

def Near (D : SimpleGraph V) (a b : V) (L : ℕ) : Prop :=
  ∃ p : D.Walk a b, p.length ≤ L

theorem Near.trans : Near D a b L → Near D b z R → Near D a z (L+R) := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩
  exact ⟨p.append q,by simpa only [Walk.length_append] using Nat.add_le_add hp hq⟩

theorem Near.symm (h : Near D a b L) : Near D b a L := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa only [Walk.length_reverse] using hp⟩

theorem Near.mono (h : Near D a b L) (hd : D ≤ G) (hl : L ≤ R) : Near G a b R := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.mapLe hd,by simpa only [Walk.length_mapLe] using hp.trans hl⟩

theorem Near.inside (h : Near G o a J) {p : D.Walk a b} (hd : D ≤ G)
    (hl : p.length ≤ H) (hm : J+H ≤ M) : Inside G o M p := by
  obtain ⟨q,hq⟩ := h
  have hlen : (q.append (p.mapLe hd)).length ≤ M := by
    rw [Walk.length_append,Walk.length_mapLe]
    exact (Nat.add_le_add hq hl).trans hm
  have hin := inside_walk (G := G) le_rfl (q.append (p.mapLe hd)) hlen
  intro v hv
  apply hin v
  rw [Walk.mem_support_append_iff,Walk.support_mapLe_eq_support]
  exact Or.inr hv

theorem neighborhood {p : (tree D key).Walk x y} {q : (tree (puncture D z) key).Walk x y}
    (hd : D ≤ G) (hp : p.IsPath) (hl : p.length ≤ L) (hz : z ∈ p.support)
    (hq : q.IsPath) (hr : q.length ≤ R) (hu : u ∈ q.support) :
    OnRoute G x y x ∧ OnRoute G x y z ∧ OnRoute G x y u ∧
      Near D x z L ∧ Near D x u R ∧ Near D z u (L+R) := by
  have hpd := tree_le D key
  have hqd : tree (puncture D z) key ≤ D :=
    (tree_le (puncture D z) key).trans (D.deleteEdges_le _)
  have hpg := hpd.trans hd
  have hqg := hqd.trans hd
  have hxz : Near D x z L := by
    obtain ⟨l,r,he⟩ := Walk.mem_support_iff_exists_append.mp hz
    rw [he,Walk.length_append] at hl
    refine ⟨l.mapLe hpd,?_⟩
    rw [Walk.length_mapLe]
    omega
  have hxu : Near D x u R := by
    obtain ⟨l,r,he⟩ := Walk.mem_support_iff_exists_append.mp hu
    rw [he,Walk.length_append] at hr
    refine ⟨l.mapLe hqd,?_⟩
    rw [Walk.length_mapLe]
    omega
  refine ⟨⟨p.mapLe hpg,hp.mapLe hpg,(p.mapLe hpg).start_mem_support⟩,
    ⟨p.mapLe hpg,hp.mapLe hpg,?_⟩,⟨q.mapLe hqg,hq.mapLe hqg,?_⟩,
    hxz,hxu,hxz.symm.trans hxu⟩
  · simpa only [Walk.support_mapLe_eq_support] using hz
  · simpa only [Walk.support_mapLe_eq_support] using hu

end PathPrinting.Blocks.Kruskal
