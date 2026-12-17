module

public import PathPrinting.ArborSwitch
public import PathPrinting.IndexAdapters

@[expose] public section
namespace PathPrinting.Physical.Reciprocal

variable {n u p : ℕ}

abbrev Rows (u p : ℕ) := Fin (2^p) → Switch.Label (1+u)
abbrev Gate (u p : ℕ) := Fin (2^p) × Switch.Gate (1+u)
abbrev Code (u p : ℕ) := List (Gate u p)

def act (g : Gate u p) (x : Rows u p) : Rows u p :=
  Function.update x g.1 (g.2.act (fun _ => false) (x g.1))

theorem involutive (g : Gate u p) : Function.Involutive (act g) := by
  intro x
  simp only [act,Function.update_self,Switch.Gate.act_involutive _ _ _,
    Function.update_idem,Function.update_eq_self]

def run (l : Code u p) (x : Rows u p) := l.foldl (fun y g => act g y) x

theorem undo (l : Code u p) (x : Rows u p) : run l.reverse (run l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons,run,List.foldl_append]
    exact (congrArg (act g) (ih (act g x))).trans (involutive g x)

def perm (l : Code u p) : Equiv.Perm (Rows u p) where
  toFun := run l
  invFun := run l.reverse
  left_inv := undo l
  right_inv x := by simpa using undo l.reverse x

def lane (i : Fin (2^p)) (c : Switch.Code (1+u)) : Code u p := c.map (i,·)

private theorem run_lane (i : Fin (2^p)) (c : Switch.Code (1+u)) (x : Rows u p) :
    run (lane i c) x = Function.update x i (c.run (fun _ => false) (x i)) := by
  induction c generalizing x with
  | nil => exact (Function.update_eq_self i x).symm
  | cons g c ih =>
    change run (lane i c) (act (i,g) x) = _
    rw [ih]
    simp only [act,Function.update_self,Function.update_idem]
    rfl

def row (u : ℕ) := Switch.scan (1+u) .readPick

def code (u p : ℕ) := (List.finRange (2^p)).flatMap fun i => lane i (row u)

private theorem batch_run (is : List (Fin (2^p))) (hi : is.Nodup) (x : Rows u p)
    (j : Fin (2^p)) :
    run (is.flatMap fun i => lane i (row u)) x j =
      if j ∈ is then (row u).run (fun _ => false) (x j) else x j := by
  induction is generalizing x with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hi
    rw [List.flatMap_cons,show ∀ c d : Code u p, run (c++d) x = run d (run c x)
      from fun _ _ => List.foldl_append,run_lane,ih ht]
    by_cases h : j = i
    · subst j
      simp [hn]
    · simp [h]

theorem code_length (u p : ℕ) : (code u p).length = 2^p * (2*(1+u)+1) := by
  have hl (is : List (Fin (2^p))) :
      (is.flatMap fun i => lane i (row u)).length = is.length*(2*(1+u)+1) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul is.length]
      simp only [lane,row,List.length_map,Switch.scan_length,Nat.add_comm]
  rw [code,hl,List.length_finRange]

def mask (x : Rows u p) : Fin (2^p) → Bool := fun i => (x i).2.2.2

/-- In the scan the first two banks are read-only. Each target starts
at one, so XOR with a mismatch yields an equality bit. -/
def setup (h : n ≤ 2^u) (x : Fin n) (y : Fin (2^p) → Word (1+u)) : Rows u p :=
  fun i => Switch.blank (flagged (indexLabel h) (some x)) (y i) true

theorem mask_eq (h : n ≤ 2^u) (x : Fin n) (y : Fin (2^p) → Word (1+u)) :
    mask (run (code u p) (setup h x y)) =
      fun i => decide (readFlag h (y i) = some x) := by
  funext i
  have he : readFlag h (y i) = some x ↔ y i = flagged (indexLabel h) (some x) :=
    ⟨fun h' => (readFlag_some h _ x h').symm,fun h' => h' ▸ readFlag_flagged h (some x)⟩
  rw [mask,code,batch_run _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange i),
    setup,row,Switch.scan_run]
  simp only [Switch.Source.pattern,Switch.blank,Switch.mismatch_eq_decide]
  simp [he]

theorem rows_card (u p : ℕ) : Fintype.card (Rows u p) = 2 ^ ((3*(1+u)+2)*2^p) := by
  unfold Rows
  rw [Fintype.card_fun,Switch.card_label,Fintype.card_fin,← pow_mul]

end PathPrinting.Physical.Reciprocal
