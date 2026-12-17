module

public import PathPrinting.KruskalPath
public import PathPrinting.CrossTest
public import PathPrinting.BandRatio

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {key : Sym2 V → ℕ}
    {x y a b : V} {p : (tree D key).Walk a b} {H M k : ℕ}
    {T : ℝ} {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

/-- A positive prefix contains the very same segment, not just some
path. No distance promise on arbitrary connected pairs is used. -/
theorem exact_test (hi : Set.InjOn key D.edgeSet) (hp : p.IsPath) (hl : p.length ≤ H)
    {b' : Bool} (ht : Test (below D key k) a b H b') :
    b' = true ↔ (below D key k).Reachable a b := by
  refine ⟨fun h => Test.yes (h ▸ ht),fun hr => ?_⟩
  exact ht.forced (p.transfer _ (before p (tree_le D key) ((route hi hp).mp hr)))
    (by rw [Walk.length_transfer]; exact_mod_cast hl)

def query [DecidableEq V] (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (key : Sym2 V → ℕ) (a b : V) (k : ℕ) : Paid Bool :=
  if a = b then ret true else ask P c H i (below D key k) a b

theorem query_meets [DecidableEq V] (h : Tuned G x y c M P i T) (hd : D ≤ G)
    (hi : Set.InjOn key D.edgeSet) (hh : 1 ≤ H) (hm : H ≤ M) (he : 5*P.θ < 1/24)
    (hp : p.IsPath) (hl : p.length ≤ H) (hin : Inside G x M p) (k : ℕ) :
    Meets (query P c H i D key a b k) (fun z => z = true ↔ (below D key k).Reachable a b)
      T P.η := by
  unfold query
  split
  · rename_i hab
    exact ret_meets (iff_of_true rfl (hab ▸ Reachable.rfl)) h.nonneg h.precision.risk.le
  · rename_i hab
    exact (ask_meets h ((below_le D key k).trans hd) hab hh hm he
      (hin _ p.start_mem_support) (hin _ p.end_mem_support)).weaken
      (fun _ ht => exact_test hi hp hl ht) le_rfl le_rfl

end PathPrinting.Blocks.Kruskal
