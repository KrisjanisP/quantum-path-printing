module

public import PathPrinting.ArborReverse
public import PathPrinting.ArborAssemble

@[expose] public section
namespace PathPrinting.Physical.Emit
open Reciprocal

variable {n u p : ℕ}

abbrev Board (u p : ℕ) := JoinLabel u p × Label u p
abbrev Stroke (u p : ℕ) := ScanGate u p ⊕ Gate u p

def start (t : Word (1+(u+p))) : Board u p :=
  (Reciprocal.empty u (zero _),blank t)

def step (h : n ≤ 2^u) (x : Request (Fin n) p) (ys : Replies (1+u) (2^p)) :
    Stroke u p → Board u p → Board u p
  | .inl g, z => (scanAct (flagged (indexLabel h) (some x.1)) ys.2 g z.1,z.2)
  | .inr g, z => (z.1,g.act (fromList ys.1 z.1.2.1) z.2)

def play (h : n ≤ 2^u) (x : Request (Fin n) p) (ys : Replies (1+u) (2^p))
    (c : List (Stroke u p)) (z : Board u p) := c.foldl (fun w g => step h x ys g w) z

variable (h : n ≤ 2^u) (x : Request (Fin n) p) (ys : Replies (1+u) (2^p))

private theorem play_append (c d : List (Stroke u p)) (z : Board u p) :
    play h x ys (c++d) z = play h x ys d (play h x ys c z) := List.foldl_append

theorem play_undo (c : List (Stroke u p)) (z : Board u p) :
    play h x ys c.reverse (play h x ys c z) = z := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons,play_append]
    refine (congrArg (step h x ys g) (ih (step h x ys g z))).trans ?_
    cases g with
    | inl g => exact Prod.ext (scan_undo (flagged (indexLabel h) (some x.1)) ys.2 [g] z.1) rfl
    | inr g => exact Prod.ext rfl (g.involutive (fromList ys.1 z.1.2.1) z.2)

private theorem play_scan (c : List (ScanGate u p)) (z : Board u p) :
    play h x ys (c.map Sum.inl) z =
      (scanRun (flagged (indexLabel h) (some x.1)) ys.2 c z.1,z.2) := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih => exact ih (step h x ys (.inl g) z)

private theorem play_emit (c : Code u p) (z : Board u p) :
    play h x ys (c.map Sum.inr) z =
      (z.1,run (fromList ys.1 z.1.2.1) c z.2) := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih => exact ih (step h x ys (.inr g) z)

def listCode (u p n : ℕ) : List (Stroke u p) :=
  (scanCode u p).map Sum.inl ++ (code u p n).map Sum.inr ++
    (scanCode u p).reverse.map Sum.inl

def listPerm : Equiv.Perm (Board u p) where
  toFun := play h x ys (listCode u p n)
  invFun := play h x ys (listCode u p n).reverse
  left_inv := play_undo h x ys _
  right_inv z := by simpa using play_undo h x ys (listCode u p n).reverse z

theorem clear_left {w : ℕ} (a : Word w) : xorWord (zero w) a = a := by
  funext i
  exact Bool.false_xor _

/-- No promises on either the lead reply or the reverse-port rows.
The low port wins, and an invalid lead suppresses even a successful scan. -/
theorem list_run (t : Word (1+(u+p))) :
    play h x ys (listCode u p n) (start t) =
      start (u := u) (p := p) (xorWord t
        (flagged (joined (indexLabel h) p) ((Adapter.indexedList h p).decode x ys))) := by
  have hu := scan_undo (flagged (indexLabel h) (some x.1)) ys.2 (scanCode u p)
    (Reciprocal.empty u (zero _))
  rw [scan_run,clear_left] at hu
  simp only [listCode,play_append,play_scan,play_emit,start,scan_run,clear_left,hu,code_run h]
  exact congrArg (fun a => (Reciprocal.empty u (p := p) (zero _),
    blank (u := u) (p := p) (xorWord t (flagged (joined (indexLabel h) p) a))))
    (fromList_eq h x ys)

theorem list_length (u p n : ℕ) :
    (listCode u p n).length ≤ 2*2^p*(8*u+p+15) + (5*u+p+5) := by
  simp only [listCode,List.length_append,List.length_reverse,List.length_map,scan_length]
  have := code_length u p n
  rw [mul_assoc]
  omega

theorem board_card (u p : ℕ) :
    Fintype.card (Board u p) ≤ 2^((3*u+8)*2^p + (5*u+4*p+6)) := by
  unfold Board
  rw [Fintype.card_prod,pow_add,card_label]
  exact Nat.mul_le_mul_right _ (join_card_le u p)

end PathPrinting.Physical.Emit
