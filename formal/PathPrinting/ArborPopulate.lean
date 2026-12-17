module

public import PathPrinting.ArborJoin

@[expose] public section
namespace PathPrinting.Physical.Reciprocal

variable {n u p : ℕ}

inductive PopWire (u : ℕ)
  | first (bit : Fin (1+u))
  | second (bit : Fin (1+u))
  | flag

/-- A load gate targets exactly one bit in one row. -/
structure PopGate (u p : ℕ) where
  row : Fin (2^p)
  wire : PopWire u

private def toggle {b : ℕ} (a : Word b) (i : Fin b) (c : Bool) : Word b :=
  Function.update a i (a i ^^ c)

def PopWire.act (w v : Word (1+u)) :
    PopWire u → Switch.Label (1+u) → Switch.Label (1+u)
  | .first i, (a, b, s, t) => (Function.update a i (a i ^^ w i), b, s, t)
  | .second i, (a, b, s, t) => (a, Function.update b i (b i ^^ v i), s, t)
  | .flag, (a, b, s, t) => (a, b, s, t ^^ true)

/-- The two source banks are read-only; the flag gate has constant control. -/
def popAct (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (g : PopGate u p) (z : Rows u p) : Rows u p :=
  Function.update z g.row (PopWire.act w (y g.row) g.wire (z g.row))

private theorem popRowAct_twice (w v : Word (1+u)) (g : PopWire u)
    (r : Switch.Label (1+u)) : PopWire.act w v g (PopWire.act w v g r) = r := by
  rcases r with ⟨a, b, s, t⟩
  cases g <;> simp [PopWire.act]

private theorem popAct_twice (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (g : PopGate u p) (z : Rows u p) : popAct w y g (popAct w y g z) = z := by
  simp only [popAct, Function.update_self, popRowAct_twice, Function.update_idem,
    Function.update_eq_self]

def popRun (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c : List (PopGate u p)) (z : Rows u p) : Rows u p :=
  c.foldl (fun z g => popAct w y g z) z

private theorem popRun_append (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c d : List (PopGate u p)) (z : Rows u p) :
    popRun w y (c ++ d) z = popRun w y d (popRun w y c z) :=
  List.foldl_append

theorem pop_undo (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (c : List (PopGate u p)) (z : Rows u p) : popRun w y c.reverse (popRun w y c z) = z := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons]
    change popRun w y (c.reverse ++ [g]) (popRun w y c (popAct w y g z)) = z
    rw [popRun_append, ih]
    exact popAct_twice w y g z

def rowPopCode (u : ℕ) : List (PopWire u) :=
  (List.finRange (1+u)).map PopWire.first ++ (List.finRange (1+u)).map PopWire.second ++
    [.flag]

def popCode (u p : ℕ) : List (PopGate u p) :=
  (List.finRange (2^p)).flatMap fun i => (rowPopCode u).map (PopGate.mk i)

def emptyRows (u p : ℕ) : Rows u p :=
  fun _ => Switch.blank (fun _ => false) (fun _ => false) false

private def rowPopRun (w v : Word (1+u)) (c : List (PopWire u))
    (r : Switch.Label (1+u)) : Switch.Label (1+u) :=
  c.foldl (fun r g => PopWire.act w v g r) r

private theorem rowPopRun_append (w v : Word (1+u)) (c d : List (PopWire u))
    (r : Switch.Label (1+u)) :
    rowPopRun w v (c ++ d) r = rowPopRun w v d (rowPopRun w v c r) :=
  List.foldl_append

private theorem fold_toggle {b : ℕ} (s a : Word b) (is : List (Fin b)) (hs : is.Nodup)
    (j : Fin b) :
    is.foldl (fun a i => toggle a i (s i)) a j = if j ∈ is then a j ^^ s j else a j := by
  induction is generalizing a with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hs
    rw [List.foldl_cons, ih _ ht]
    by_cases h : j = i
    · subst j
      simp [hn, toggle]
    · simp [h, toggle]

private theorem rowPopRun_first (w v : Word (1+u)) (is : List (Fin (1+u)))
    (r : Switch.Label (1+u)) :
    rowPopRun w v (is.map PopWire.first) r =
      (is.foldl (fun a i => toggle a i (w i)) r.1, r.2) := by
  induction is generalizing r with
  | nil => rfl
  | cons i is ih =>
    change rowPopRun w v (is.map PopWire.first) (PopWire.act w v (.first i) r) = _
    rw [ih]
    rfl

private theorem rowPopRun_second (w v : Word (1+u)) (is : List (Fin (1+u)))
    (r : Switch.Label (1+u)) :
    rowPopRun w v (is.map PopWire.second) r =
      (r.1, is.foldl (fun b i => toggle b i (v i)) r.2.1, r.2.2) := by
  induction is generalizing r with
  | nil => rfl
  | cons i is ih =>
    change rowPopRun w v (is.map PopWire.second) (PopWire.act w v (.second i) r) = _
    rw [ih]
    rfl

private theorem rowPopRun_code (w v : Word (1+u)) (r : Switch.Label (1+u)) :
    rowPopRun w v (rowPopCode u) r =
      (fun i => r.1 i ^^ w i, fun i => r.2.1 i ^^ v i, r.2.2.1, r.2.2.2 ^^ true) := by
  have hw (s a : Word (1+u)) :
      (List.finRange (1+u)).foldl (fun a i => toggle a i (s i)) a =
        fun i => a i ^^ s i := by
    funext j
    rw [fold_toggle s a _ (List.nodup_finRange _) j, ite_eq_left (List.mem_finRange j)]
  simp only [rowPopCode, rowPopRun_append, rowPopRun_first, rowPopRun_second, hw]
  rfl

private theorem popRun_lane (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (i : Fin (2^p)) (c : List (PopWire u)) (z : Rows u p) :
    popRun w y (c.map (PopGate.mk i)) z = Function.update z i (rowPopRun w (y i) c (z i)) := by
  induction c generalizing z with
  | nil => exact (Function.update_eq_self i z).symm
  | cons g c ih =>
    change popRun w y (c.map (PopGate.mk i)) (popAct w y ⟨i, g⟩ z) = _
    rw [ih]
    simp only [popAct, Function.update_self, Function.update_idem]
    rfl

private theorem popRun_batch (w : Word (1+u)) (y : Fin (2^p) → Word (1+u))
    (is : List (Fin (2^p))) (hi : is.Nodup) (z : Rows u p) (j : Fin (2^p)) :
    popRun w y (is.flatMap fun i => (rowPopCode u).map (PopGate.mk i)) z j =
      if j ∈ is then rowPopRun w (y j) (rowPopCode u) (z j) else z j := by
  induction is generalizing z with
  | nil => simp [popRun]
  | cons i is ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hi
    rw [List.flatMap_cons, popRun_append, popRun_lane, ih ht]
    by_cases h : j = i
    · subst j
      simp [hn]
    · simp [h]

theorem pop_setup (h : n ≤ 2^u) (x : Fin n) (y : Fin (2^p) → Word (1+u)) :
    popRun (flagged (indexLabel h) (some x)) y (popCode u p) (emptyRows u p) = setup h x y := by
  funext j
  rw [popCode, popRun_batch _ _ _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange j),
    rowPopRun_code]
  simp [emptyRows, setup, Switch.blank]

theorem pop_length (u p : ℕ) : (popCode u p).length = 2^p * (2*(1+u)+1) := by
  have hl (is : List (Fin (2^p))) :
      (is.flatMap fun i => (rowPopCode u).map (PopGate.mk i)).length =
        is.length * (2*(1+u)+1) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul is.length]
      simp only [List.length_map, rowPopCode, List.length_append, List.length_finRange,
        List.length_singleton]
      omega
  rw [popCode, hl, List.length_finRange]

end PathPrinting.Physical.Reciprocal
