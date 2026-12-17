module

public import PathPrinting.TagBits

@[expose] public section

namespace PathPrinting.Forest.Direction

def put : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, n => decide (n%2=1) :: put w (n/2)

def get : ℕ → List Bool → ℕ × List Bool
  | 0, xs => (0, xs)
  | _+1, [] => (0, [])
  | w+1, b :: xs =>
      let (n, rest) := get w xs
      ((if b then 1 else 0) + 2*n, rest)

theorem put_length (w n : ℕ) : (put w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [put, ih]

theorem get_put (w n : ℕ) (hn : n < 2^w) (xs : List Bool) :
    get w (put w n ++ xs) = (n,xs) := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simp at hn; omega
    subst n
    rfl
  | succ w ih =>
    have hd : n / 2 < 2^w := by
      rw [pow_succ] at hn
      omega
    simp only [put, List.cons_append, get, ih _ hd]
    split <;> rename_i h <;> simp_all <;> omega

def store {r L : ℕ} (a : Code r L) : List Bool :=
  put (Nat.clog 2 (r+1)) a.index.size ++
  put (Nat.clog 2 (r+1)) a.exponent.val ++
  put (Nat.clog 2 L) a.pos.val ++
  put a.index.size a.index

def load (r L : ℕ) (xs : List Bool) : Option (Code r L × List Bool) :=
  let (sz, xs) := get (Nat.clog 2 (r+1)) xs
  let (ex, xs) := get (Nat.clog 2 (r+1)) xs
  let (pos, xs) := get (Nat.clog 2 L) xs
  let (index, xs) := get sz xs
  if hp : pos < L then
    if he : ex < r+1 then
      some (⟨⟨pos,hp⟩, ⟨ex,he⟩, index⟩, xs)
    else none
  else none

theorem load_store {r L : ℕ} (a : Code r L) (hk : a.index < 2^r)
    (xs : List Bool) : load r L (store a ++ xs) = some (a,xs) := by
  obtain ⟨hs, he, hp⟩ := meta_fits a hk
  simp only [store, List.append_assoc, load, get_put _ _ hs, get_put _ _ he,
    get_put _ _ hp, get_put _ _ (Nat.lt_size_self a.index), a.pos.isLt,
    a.exponent.isLt, ↓reduceDIte]

theorem store_length {r L : ℕ} (a : Code r L) :
    (store a).length = metaBits r L + a.index.size := by
  simp [store, metaBits, put_length]
  omega

end PathPrinting.Forest.Direction
