module

public import PathPrinting.BitPadded

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

/-- Fixed addresses outside the buffer denote the constant false. -/
def atBit (j i : ℕ) : Tap d w :=
  if h : j < d ∧ i < w then .read (⟨j,h.1⟩,⟨i,h.2⟩) else .const false

def chunk (a : Buffer d w) (j : ℕ) : BitVec w :=
  (BitVec.iunfoldr (fun i _ => ((),(atBit j i.val).eval a)) ()).2

def oneBit (w : ℕ) (b : Bool) := BitVec.setWidth w (.ofBool b)

theorem chunk_at (a : Buffer d w) (j : ℕ) (i : Fin w) :
    (chunk a j).getLsbD i.val = (atBit j i.val).eval a :=
  BitVec.iunfoldr_getLsbD (f := fun i _ => ((),(atBit j i.val).eval a))
    (fun _ => ()) i (fun _ => rfl)

theorem tap_at (a : Buffer d w) (j i : ℕ) :
    (atBit j i).eval a = (chunk a j).getLsbD i := by
  by_cases hi : i < w
  · exact (chunk_at a j ⟨i,hi⟩).symm
  simp [atBit,hi,Tap.eval,BitVec.getLsbD_of_ge _ _ (by omega : w ≤ i)]

theorem chunk_bit (a : Buffer d w) {j : ℕ} (hj : j < d) (i : Fin w) :
    (chunk a j).getLsbD i.val = a (⟨j,hj⟩,i) := by
  rw [chunk_at]
  simp [atBit,Tap.eval,hj]

theorem chunk_ext {a b : Buffer d w} (h : ∀ j, j < d → chunk a j = chunk b j) : a = b := by
  funext ⟨j,i⟩
  rw [← chunk_bit a j.isLt i,← chunk_bit b j.isLt i,h j j.isLt]

theorem oneBit_zero (hw : 0 < w) (u : Bool) : (oneBit w u).getLsbD 0 = u := by
  simp [oneBit,hw]

def takeBit (j i : ℕ) : Cell d w :=
  ⟨atBit j i,.const false,.const false,fun a _ _ => a⟩

def lowBit (u : Cell d w) (i : ℕ) : Cell d w :=
  if i = 0 then u else ⟨.const false,.const false,.const false,fun a _ _ => a⟩

theorem takeBit_eval (a : Buffer d w) (j i : ℕ) :
    (takeBit j i).eval a = (chunk a j).getLsbD i := tap_at _ _ _

theorem lowBit_eval (a : Buffer d w) (u : Cell d w) (i : Fin w) :
    (lowBit u i.val).eval a = (oneBit w (u.eval a)).getLsbD i.val := by
  by_cases hi : i.val = 0
  · rw [hi,oneBit_zero (by omega)]
    rfl
  simp [lowBit,hi,Cell.eval,Tap.eval,oneBit,BitVec.getLsbD_ofBool]

theorem chunk_line (l : Line d w) (a : Buffer d w) {j : ℕ} (hj : j < d) (x : BitVec w)
    (h : ∀ i : Fin w, (l (⟨j,hj⟩,i)).eval a = x.getLsbD i.val) : chunk (l.eval a) j = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [chunk_bit _ hj (⟨i,hi⟩ : Fin w)]
  exact h ⟨i,hi⟩

theorem chunk_encode {S : Type} (A : Bank S w) (s : S) {j : ℕ} (hj : j < d) :
    chunk (encode d A s) j = if h : j < A.length then A[j] s else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [chunk_bit _ hj (⟨i,hi⟩ : Fin w)]
  by_cases h : j < A.length <;> simp [encode,h]

end PathPrinting.Bits
