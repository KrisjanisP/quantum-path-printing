module

public import PathPrinting.TriadTurn

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin

variable {k n d h g a m l : ℕ}

def names (hn : n ≤ 2^h) (x y : Fin n) : Names h := (Fin.castLE hn x, Fin.castLE hn y)

theorem sort_eq (hn : n ≤ 2^h) (x y : Fin n) :
    side (names hn x y) (decide ((names hn x y).2.val < (names hn x y).1.val)) =
      edgeName hn s(x,y) := by
  rw [edgeName,← Forest.namedEnds_sorted,Forest.namedEnds_fin]
  by_cases hxy : x ≤ y
  · simp [side,names,hxy,show ¬ y.val < x.val by omega]
  · simp [side,names,hxy,show y.val < x.val by omega]

def applyNet (p : Net k h d) : Names h × Board k h d → Names h × Board k h d
  | (v,s) => (v,sweep Switch.act v p s)

def permute (p : Net k h d) : Equiv.Perm (Names h × Board k h d) where
  toFun := applyNet p
  invFun := applyNet p.reverse
  left_inv := by
    rintro ⟨v,s⟩
    exact congrArg (Prod.mk v) (sweep_back _ _ (Switch.inv v) p s)
  right_inv := by
    rintro ⟨v,s⟩
    have he := sweep_back _ _ (Switch.inv v) p.reverse s
    rw [List.reverse_reverse] at he
    exact congrArg (Prod.mk v) he

/-- The tape, vertex field width and cutoff determine the list.
The number of bits in the time field does not enter the circuit. -/
def cutList (k n d g h : ℕ) (hr : rank k ≤ 160*h) (a : ℕ)
    (z : Fin l → Fin (digits n d g (32*h)) → Bool) (q : ℕ) : Net k h d :=
  ordered (inspect (fun j => build k n d g h hr (z j)) a q)

theorem prefix_run (hr : rank k ≤ 160*h) (hn : n ≤ 2^h)
    (hl : l < 2^m) (hs : l < 2^h) (ha : a ≤ h) (hw : n ≤ 2^a)
    (z : Fin l → Fin (digits n d g (32*h)) → Bool) (q : ℕ) (x y : Fin n) (t : Bool) :
    permute (cutList k n d g h hr a z q) (names hn x y,ready t) =
      (names hn x y,ready (t ^^ decide ((deck (pick k n d g h hr) m a z).key s(x,y) < q))) := by
  have hp (j : Fin l) :
      execute (build k n d g h hr (z j)) (taps (edgeName hn s(x,y))) (0,0,0,0,0,0) =
        (0,0,0,0,0,digit (pick k n d g h hr (z j) s(x,y))) := by
    have he := congrArg Prod.snd (build_run hr hn (z j) s(x,y) 0)
    rw [zero_add] at he
    exact he
  change (names hn x y,sweep Switch.act (names hn x y) (cutList k n d g h hr a z q) (ready t)) = _
  rw [cutList,ordered_run,sort_eq,
    inspect_result (pick k n d g h hr) z hl ha hw hn hs _ s(x,y) hp]

theorem prefix_length (hr : rank k ≤ 160*h) (hh : 1 ≤ h) (hd : d ≤ h)
    (z : Fin l → Fin (digits n d g (32*h)) → Bool) (a q : ℕ) :
    (cutList k n d g h hr a z q).length ≤ gates l h (2000000*h^4) := by
  apply ordered_length
  intro j
  exact (script_price k h d _).trans (estimate hh hr hd).1

end PathPrinting.Blocks.Triad
