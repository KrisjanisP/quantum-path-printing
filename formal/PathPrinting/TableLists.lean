module

public import PathPrinting.TableShape

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

def packList {X Y : Type} (n : ℕ) (f : X → Y) (l : List X) : Fin n → Option Y :=
  fun i => (l[i.val]?).map f

theorem packList_inj {X Y : Type} {n : ℕ} {f : X → Y} {l r : List X}
    (hl : l.length ≤ n) (hr : r.length ≤ n)
    (hf : ∀ x ∈ l, ∀ y ∈ r, f x = f y → x = y)
    (he : packList n f l = packList n f r) : l = r := by
  apply List.ext_getElem?'
  intro i hi
  have hin : i < n := lt_of_lt_of_le hi (max_le hl hr)
  have h := congrFun he ⟨i, hin⟩
  change (l[i]?).map f = (r[i]?).map f at h
  cases hli : l[i]? with
  | none =>
    cases hri : r[i]? with
    | none => rfl
    | some y => simp [hli, hri] at h
  | some x =>
    cases hri : r[i]? with
    | none => simp [hli, hri] at h
    | some y =>
      have hxy : f x = f y := by simpa [hli, hri] using h
      have : x = y := hf x (List.mem_of_getElem? hli) y (List.mem_of_getElem? hri) hxy
      simp [this]

def packSet {X : Type} [LinearOrder X] (n : ℕ) (S : Finset X) : Fin n → Option X :=
  packList n id (S.sort (· ≤ ·))

theorem packSet_inj {X : Type} {n : ℕ} [LinearOrder X] {S T : Finset X}
    (hs : S.card ≤ n) (ht : T.card ≤ n)
    (he : packSet n S = packSet n T) : S = T := by
  have h : S.sort (· ≤ ·) = T.sort (· ≤ ·) :=
    packList_inj (by simpa using hs) (by simpa using ht) (by intros; assumption) he
  ext x
  have := congrArg (x ∈ ·) h
  simpa using this

def capNat (m x : ℕ) : Fin (m+1) :=
  ⟨min x m, Nat.lt_succ_of_le (min_le_right x m)⟩

theorem capNat_inj {m x y : ℕ} (hx : x ≤ m) (hy : y ≤ m)
    (he : capNat m x = capNat m y) : x = y := by
  have h := congrArg Fin.val he
  simpa [capNat, min_eq_left hx, min_eq_left hy] using h

end PathPrinting.Balls.Table
