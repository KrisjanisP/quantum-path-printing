module

public import PathPrinting.BallDepth
public import PathPrinting.BallMerge
public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting
open Confidence

namespace Paid
variable {A B : Type} {p : Paid A} {f : A → Paid B} {P : A → ℝ → Prop}
  {Q : B → ℝ → Prop} {δ ε : ℝ}

/-- The postcondition may relate a reply to its actual invoice. In
particular it can certify a packing of the charges of all visited nodes. -/
def Ensures (p : Paid A) (P : A → ℝ → Prop) (δ : ℝ) :=
  miss p (fun z => P z.1 z.2) ≤ δ

theorem Ensures.weaken (hp : Ensures p P δ) {R : A → ℝ → Prop}
    (h : ∀ a t, P a t → R a t) (he : δ ≤ ε) : Ensures p R ε :=
  (miss_mono (fun a ha => h a.1 a.2 ha)).trans (hp.trans he)

theorem Ensures.seq (hp : Ensures p P δ) (he : 0 ≤ ε)
    (hf : ∀ a t, P a t → Ensures (f a) (fun b s => Q b (t+s)) ε) :
    Ensures (Paid.seq p f) Q (δ+ε) := by
  unfold Ensures Paid.seq
  refine miss_bind hp he ?_
  rintro ⟨a,t⟩ ha
  unfold miss
  rw [PMF.toOuterMeasure_map_apply]
  simpa only [Ensures,miss,Set.preimage_ofPred_eq,Nat.cast_add] using hf a t ha

theorem Ensures.send (hp : Ensures p P δ) {g : A → B}
    (h : ∀ a t, P a t → Q (g a) t) : Ensures (Paid.send p g) Q δ := by
  unfold Ensures Paid.send miss
  rw [PMF.toOuterMeasure_map_apply]
  exact (miss_mono (fun z hz => h z.1 z.2 hz)).trans hp

theorem ensures_ret {a : A} (h : P a 0) (hd : 0 ≤ δ) : Ensures (ret a) P δ := by
  unfold Ensures ret
  rw [miss_pure (by simpa using h)]
  exact hd

end Paid

namespace Balls
open Locality SimpleGraph

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {s t x y : V} {p : G.Walk s t}
  {b A : ℕ} {η : ℝ} {X Y Z : Finset V} {I : Span p.length}

abbrev Reply (V : Type) := Grid V ⊕ Finset V
abbrev Node (V : Type) := Finset V → Finset V → Paid (Reply V)

def Route (G : SimpleGraph V) (x y : V) (r : List V) :=
  ∃ w : G.Walk x y, w.length = G.dist x y ∧ r = w.support.tail

def Hint (p : G.Walk s t) (b : ℕ) (η : ℝ) (I : Span p.length)
    (x y : V) : List V ⊕ V → Prop
  | .inl r => Route G x y r
  | .inr z => G.dist x y = G.dist x z + G.dist z y ∧
      ∃ k, SplitAt η I k ∧ near G (p.getVert k) (boundaryRadius b) z

structure ExactGrid (p : G.Walk s t) (b : ℕ) (η : ℝ) (I : Span p.length)
    (X Y : Finset V) (g : Grid V) : Prop where
  size : g.length = X.card * Y.card
  exact : ∀ x ∈ X, ∀ y ∈ Y, (getCell g x y).1 = G.dist x y
  hint : ∀ x ∈ X, ∀ y ∈ Y, Hint p b η I x y (getCell g x y).2

/-- The base response must be an actual short table; no split hint is
permitted there. The cap R is supplied by the preliminary search. -/
def GoodReply (p : G.Walk s t) (b A R : ℕ) (η : ℝ) (I : Span p.length)
    (X Y : Finset V) : Reply V → Prop
  | .inl g => g.length = X.card * Y.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∃ r, getCell g x y = (G.dist x y, .inl r) ∧
        Route G x y r ∧ G.dist x y ≤ R
  | .inr Z => Divider p b A I.left I.right η Z

structure Reliable (ask : Node V) (p : G.Walk s t) (b A R : ℕ) (η : ℝ)
    (f : Span p.length → ℝ) (δ : ℝ) : Prop where
  positive : 0 < A
  shrink : η ≤ 1
  risk : 0 ≤ δ
  localLaw : ∀ (I : Span p.length) (X Y : Finset V),
    Boundary p b A I.left X → Boundary p b A I.right Y →
    Paid.Meets (ask X Y) (GoodReply p b A R η I X Y) (f I) δ

def joinCell (Z : Finset V) (hz : Z.Nonempty) (l r : Grid V) (x y : V) : Cell V :=
  let cost := fun z => (getCell l x z).1 + (getCell r z y).1
  let z := best Z hz cost
  (cost z,.inr z)

theorem exact_local {R : ℕ} {g : Grid V} (h : GoodReply p b A R η I X Y (.inl g)) :
    ExactGrid p b η I X Y g := by
  refine ⟨h.1,?_,?_⟩
  · intro x hx y hy
    obtain ⟨r,he,_⟩ := h.2 x hx y hy
    rw [he]
  · intro x hx y hy
    obtain ⟨r,he,hr,_⟩ := h.2 x hx y hy
    rw [he]
    exact hr

theorem exact_join {l r : Grid V} (hx : Boundary p b A I.left X)
    (hy : Boundary p b A I.right Y) (h : Divider p b A I.left I.right η Z)
    {k : ℕ} (hs : SplitAt η I k) (hz : Boundary p b A k Z)
    (hl : ExactGrid p b η hs.first X Z l) (hr : ExactGrid p b η hs.last Z Y r) :
    ExactGrid p b η I X Y (tabulate X Y (joinCell Z h.nonempty l r)) := by
  have hm (x : V) (hX : x ∈ X) (y : V) (hY : y ∈ Y) :
      ∃ z ∈ Z, joinCell Z h.nonempty l r x y = (G.dist x y,.inr z) ∧
        G.dist x y = G.dist x z + G.dist z y := by
    let c := fun z => (getCell l x z).1 + (getCell r z y).1
    let z := best Z h.nonempty c
    obtain ⟨hz',hmin⟩ := best_spec Z h.nonempty c
    have he (v : V) (hv : v ∈ Z) : c v = G.dist x v + G.dist v y := by
      unfold c
      rw [hl.exact _ hX _ hv,hr.exact _ hv _ hY]
    have hd : G.dist x y = c z := by
      rw [(h.table (hx.close _ hX) (hy.close _ hY)).1]
      exact (Finset.inf'_congr h.nonempty rfl (fun v hv => (he v hv).symm)).trans hmin.symm
    refine ⟨z,hz',?_,hd.trans (he z hz')⟩
    change (c z,Sum.inr z) = _
    rw [hd]
  refine ⟨tabulate_size _ _ _,?_,?_⟩
  · intro x hX y hY
    obtain ⟨_,_,he,_⟩ := hm x hX y hY
    rw [getCell_tabulate _ hX hY,he]
  · intro x hX y hY
    obtain ⟨z,hz',he,hd⟩ := hm x hX y hY
    rw [getCell_tabulate _ hX hY,he]
    exact ⟨hd,k,hs,hz.close z hz'⟩

end Balls
end PathPrinting
