module

public import PathPrinting.BallRoute
public import PathPrinting.BallTable

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Locality Paid

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A i j : ℕ} {α η δ : ℝ}

def quickRadius (b : ℕ) (α : ℝ) := 4*minimumLength b α+2*boundaryRadius b
def baseRadius (b : ℕ) (α : ℝ) := 4*minimumLength b α+6*boundaryRadius b

def baseGrid (G : SimpleGraph V) (A R : ℕ) (X Y : Finset V) :=
  tabulate X Y fun u v =>
    let l := localTail G A u v R
    (l.length,.inl l)

/-- The service is called only after the preliminary search missed the
other representative. It receives neither boundary sets nor indices. -/
abbrev Service (V : Type) := V → V → Paid (Finset V)

def node (G : SimpleGraph V) (b A : ℕ) (α : ℝ) (serve : Service V) : Node V :=
  fun X Y =>
    if h : X.Nonempty ∧ Y.Nonempty then
      let x := X.min' h.1
      let y := Y.min' h.2
      match explore G A (fun _ => True) x (quickRadius b α) with
      | none => ret (.inl [])
      | some S =>
        if y ∈ S then ret (.inl (baseGrid G A (baseRadius b α) X Y))
        else (serve x y).send Sum.inr
    else ret (.inl [])

theorem base_good {X Y : Finset V} {R : ℕ} {I : Span p.length}
    (hc : ∀ x ∈ X, (vertices G x R).card ≤ A)
    (hn : ∀ x ∈ X, ∀ y ∈ Y, near G x R y) :
    GoodReply p b A R η I X Y (.inl (baseGrid G A R X Y)) := by
  refine ⟨tabulate_size _ _ _,?_⟩
  intro x hx y hy
  have h := hn x hx y hy
  obtain ⟨w,hw,hl⟩ := localTail_spec (hc x hx) h
  refine ⟨w.support.tail,?_,⟨w,hw,rfl⟩,h.2⟩
  rw [baseGrid,getCell_tabulate _ hx hy]
  simp [hl,hw]

theorem Promise.node (P : Promise p b A α) (hη : η ≤ 1) (hδ : 0 ≤ δ)
    {f : Span p.length → ℝ} (hf : ∀ I, 0 ≤ f I) {serve : Service V}
    (hs : ∀ (I : Span p.length) (x y : V), Window p b A α I.left I.right x y →
      Meets (serve x y) (Divider p b A I.left I.right η) (f I) δ) :
    Reliable (Balls.node G b A α serve) p b A (baseRadius b α) η f δ := by
  refine ⟨P.radius.trans P.bound,hη,hδ,?_⟩
  intro I X Y hX hY
  have hn := And.intro hX.inhabited hY.inhabited
  let x := X.min' hn.1
  let y := Y.min' hn.2
  have hx := hX.close x (X.min'_mem _)
  have hy := hY.close y (Y.min'_mem _)
  obtain ⟨hq,hb,hnear⟩ := P.base (I.lt.le.trans I.bound) hx hy
    (show α ≤ 2*α by linarith [P.pos])
  have he := explore_complete G A (fun _ => True) x (quickRadius b α) hq (by simp)
  simp only [Balls.node,dite_eq_left hn]
  rw [he]
  dsimp only
  by_cases hm : y ∈ vertices G x (quickRadius b α)
  · rw [ite_eq_left hm]
    apply ret_meets _ (hf I) hδ
    exact base_good (fun u hu => hb _ (hX.close _ hu)) (fun u hu v hv =>
      hnear ((mem_vertices _ _ _ _).mp hm) u v (hX.close _ hu) (hY.close _ hv))
  · rw [ite_eq_right hm]
    have hw := P.window I.lt.le I.bound hx hy (fun h => hm ((mem_vertices _ _ _ _).mpr h))
    exact (hs I x y hw).send (fun _ h => h)

end PathPrinting.Balls
