module

public import PathPrinting.KruskalStep
public import PathPrinting.KruskalBits

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} {D G : SimpleGraph V} {key : Sym2 V → ℕ} {a b x y : V}
    {p : (tree D key).Walk a b} {T δ : ℝ}
    {d H M : ℕ} {decode : ℕ → V × V} {read : V → V → ℕ → Paid Bool}

/-- Only actual edge codes need to round-trip. -/
structure Fits (D : SimpleGraph V) (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V) : Prop where
  bound : ∀ e ∈ D.edgeSet, key e < 2^d
  extract : ∀ e ∈ D.edgeSet, s((decode (key e)).1,(decode (key e)).2) = e

theorem Fits.inj (h : Fits D key d decode) : Set.InjOn key D.edgeSet := by
  intro e he f hf hkey
  exact (h.extract e he).symm.trans (by rw [hkey,h.extract _ hf])

theorem Fits.sub (h : Fits G key d decode) (hd : D ≤ G) : Fits D key d decode :=
  ⟨fun _ he => h.bound _ (edgeSet_mono hd he),fun _ he => h.extract _ (edgeSet_mono hd he)⟩

/-- This contract is local to the specified route. -/
def Answers (D : SimpleGraph V) (key : Sym2 V → ℕ) (read : V → V → ℕ → Paid Bool)
    (p : (tree D key).Walk a b) (T δ : ℝ) : Prop :=
  ∀ ⦃u v⦄ (w : (tree D key).Walk u v), w.IsSubwalk p → ∀ k,
    Meets (read u v k) (fun z => z = true ↔ (below D key k).Reachable u v) T δ

theorem Answers.sub (h : Answers D key read p T δ) {u v : V} {w : (tree D key).Walk u v}
    (hw : w.IsSubwalk p) : Answers D key read w T δ :=
  fun _ _ q hq => h q (hq.trans hw)

theorem answers [Fintype V] [DecidableEq V] {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}
    (h : Tuned G x y c M P i T) (hd : D ≤ G) (hi : Set.InjOn key D.edgeSet)
    (hh : 1 ≤ H) (hm : H ≤ M) (he : 5*P.θ < 1/24)
    (hp : p.IsPath) (hl : p.length ≤ H) (hin : Inside G x M p) :
    Answers D key (query P c H i D key) p T P.η := by
  intro u v w hw k
  apply query_meets h hd hi hh hm he (Walk.isPath_of_isSubwalk hw hp) _ (hin.sub hw)
  obtain ⟨l,r,heq⟩ := hw
  rw [heq,Walk.length_append,Walk.length_append] at hl
  omega

theorem maximum_meets (hc : Fits D key d decode) (hp : p.IsPath) (hδ : 0 ≤ δ)
    (hr : Answers D key read p T δ) {u v : V} (hs : Split key p u v) :
    Meets (locate (read a b) d 0) (· = key s(u,v)) (d*T) (d*δ) := by
  apply locate_meets hδ _ (Nat.zero_le _)
  · rw [zero_add]
    exact hc.bound _ (edgeSet_mono (tree_le D key) (p.edges_subset_edgeSet hs.top.1))
  · intro k
    exact (hr p p.isSubwalk_rfl k).weaken
      (fun _ hz => hz.trans (hs.first hc.inj hp)) le_rfl le_rfl

end PathPrinting.Blocks.Kruskal
