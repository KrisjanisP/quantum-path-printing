module

public import PathPrinting.KruskalFuel
public import PathPrinting.TreeMeet

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid
variable {V : Type} {G T D : SimpleGraph V} {x y z : V}
    {key : Sym2 V → ℕ} {n : ℕ} {A B δ ε : ℝ}
    {step : V → V → Paid (V × V)} {point : V → Paid V}

def Early (T : SimpleGraph V) (x z u : V) (b : Bool) : Prop :=
  ∃ m, Median T x z u m ∧ (b = true ↔ m ≠ z)

theorem early_pins (hz : OnRoute T x y z) (hne : x ≠ z) :
    Early T x z x true ∧ Early T x z y false := by
  obtain ⟨p,hp,hm⟩ := hz
  obtain ⟨l,r,rfl⟩ := Walk.mem_support_iff_exists_append.mp hm
  have hl := hp.of_append_left
  have hr := hp.of_append_right
  exact ⟨⟨x,⟨⟨l,hl,l.start_mem_support⟩,⟨.nil,.nil,by simp⟩,
    ⟨l.reverse,hl.reverse,l.reverse.end_mem_support⟩⟩,iff_of_true rfl hne⟩,
    ⟨z,⟨⟨l,hl,l.end_mem_support⟩,⟨_,hp,hm⟩,⟨r,hr,r.start_mem_support⟩⟩,by simp⟩⟩

def earlier [DecidableEq V] (point : V → Paid V) (z u : V) : Paid Bool :=
  (point u).send fun m => decide (m ≠ z)

/-- Find the jump on the avoiding route. The last projection is
measured afresh, so neither the route nor earlier medians are stored. -/
def movePin [DecidableEq V] (step : V → V → Paid (V × V)) (point : V → Paid V)
    (n : ℕ) (x y z : V) : Paid V :=
  (findStep step (earlier point z) n x y).seq fun e => point e.1

theorem Jump.move {p : D.Walk x y} {e : V × V} {m : V}
    (h : Jump (Early T x z) p e) (ht : T.IsAcyclic)
    (hd : D ≤ G) (hp : p.IsPath) (hn : z ∉ p.support)
    (hm : Median T x z e.1 m) : Move G T x y z m e.1 e.2 := by
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩,h,hs⟩ := h
  have hu := hs.support_subset (Walk.cons h .nil).start_mem_support
  have hv := hs.support_subset (Walk.cons h .nil).end_mem_support
  have hu' : e.1 ≠ z := fun he => hn (he ▸ hu)
  have hv' : e.2 ≠ z := fun he => hn (he ▸ hv)
  have he := (median ht ha.1.reach ha.2.1.reach).unique hm ha
  have heb : b = z := by_contra fun hne => Bool.false_ne_true (hb'.mpr hne)
  have hmap := hp.mapLe hd
  have hin (u : V) (h : u ∈ p.support) : OnRoute G x y u :=
    ⟨_,hmap,by simpa only [Walk.support_mapLe_eq_support] using h⟩
  refine ⟨⟨hd h,hin _ hu,hin _ hv⟩,⟨hu',hv'⟩,?_,hm,he.symm ▸ ha'.mp rfl,heb ▸ hb⟩
  intro hr
  exact hn (by simpa only [Walk.support_mapLe_eq_support] using hr (p.mapLe hd))

theorem movePin_meets [DecidableEq V] {p : D.Walk x y} (ht : T.IsAcyclic) (hd : D ≤ G)
    (hz : OnRoute T x y z) (hx : x ≠ z) (hxy : x ≠ y) (hn : z ∉ p.support)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hp : Ready key step A δ n p)
    (hpoint : ∀ u ∈ p.support, Meets (point u) (Median T x z u) B ε) :
    Meets (movePin step point n x y z) (fun m => ∃ u v, Move G T x y z m u v)
      (n*(A+2*B)+B) (n*(δ+2*ε)+ε) := by
  obtain ⟨hl,hr⟩ := early_pins hz hx
  have hs : ∀ u ∈ p.support, Meets (earlier point z u) (Early T x z u) B ε :=
    fun u hu => (hpoint u hu).send fun m hm => ⟨m,hm,decide_eq_true_iff⟩
  apply (findStep_meets ha hδ hb hε hp hxy hl hr hs).seq hε
  intro e he
  obtain ⟨h,hw⟩ := he.2.2
  exact (hpoint _ (hw.support_subset (Walk.cons h .nil).start_mem_support)).weaken
    (fun _ hm => ⟨_,_,he.move ht hd hp.simple hn hm⟩) le_rfl le_rfl

end PathPrinting.Blocks.Kruskal
