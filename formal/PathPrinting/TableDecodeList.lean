module

public import PathPrinting.TableLists

@[expose] public section
namespace PathPrinting.Balls.Table

def readList {X Y : Type} {n : ℕ} (g : Y → X) (v : Fin n → Option Y) : List X :=
  (List.ofFn v).filterMap (fun x => x.map g)

theorem readList_length {X Y : Type} {n : ℕ} (g : Y → X) (v : Fin n → Option Y) :
    (readList g v).length ≤ n := by
  simpa [readList] using List.length_filterMap_le (f := fun x => x.map g) (l := List.ofFn v)

theorem readList_pack {X Y : Type} {f : X → Y} {g : Y → X} {l : List X} {n : ℕ}
    (hl : l.length ≤ n) (hg : ∀ x ∈ l, g (f x) = x) :
    readList g (packList n f l) = l := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    simp [readList]
  | succ n ih =>
    cases l with
    | nil => simp [readList, packList]
    | cons x xs =>
      have hlen : xs.length ≤ n := Nat.le_of_succ_le_succ hl
      have hx : g (f x) = x := hg x (by simp)
      have hxs : ∀ y ∈ xs, g (f y) = y := by
        intro y hy
        exact hg y (by simp [hy])
      have htail : (fun i : Fin n => packList (n + 1) f (x :: xs) i.succ) =
          packList n f xs := by
        funext i
        simp [packList]
      simp only [readList, List.ofFn_succ, List.filterMap_cons]
      rw [htail]
      simpa [packList, hx, readList] using ih hlen hxs

end PathPrinting.Balls.Table
