module

public import PathPrinting.BitThreshold
public import PathPrinting.BitSerial

@[expose] public section
namespace PathPrinting.Bits

abbrev Memory (b : ℕ) := Duo 7 (width b)

variable {b : ℕ}

/-- View an existing block of wires as a word. This is the decoding
map in the specification and does not allocate another data register. -/
def wordAt (a : Buffer 7 (width b)) (j : Fin 7) : BitVec (width b) :=
  (BitVec.iunfoldr (fun i _ => ((), a (j,i))) ()).2

theorem wordAt_bit (a : Buffer 7 (width b)) (j : Fin 7) (i : Fin (width b)) :
    (wordAt a j).getLsbD i.val = a (j,i) :=
  BitVec.iunfoldr_getLsbD (f := fun i _ => ((),a (j,i))) (fun _ => ()) i (fun _ => rfl)

theorem wordAt_encode {A : Bank (ClockIn b) (width b)} {j : ℕ}
    (hj : j < 7) (ha : j < A.length) (s : ClockIn b) :
    wordAt (encode 7 A s) ⟨j,hj⟩ = A[j] s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordAt_bit _ _ (⟨i,hi⟩ : Fin (width b))]
  exact encode_at hj ha _ s

def Loaded (s : ClockIn b) (src : Bool) (m : Memory b) :=
  wordAt (m src) 0 = clock b s

private def duplicate (b : ℕ) : Line 7 (width b) :=
  fun (j,i) => ⟨.read (0,i),.const false,.const false,
    fun x _ _ => decide (j.val < 2) && x⟩

private theorem duplicate_eq (s : ClockIn b) {src : Bool} {m : Memory b}
    (h : Loaded s src m) :
    (duplicate b).eval (m src) = encode 7 [clock b,clock b] s := by
  funext ⟨j,i⟩
  have he : m src (0,i) = (clock b s).getLsbD i.val := by
    rw [← wordAt_bit (m src) 0 i]
    exact congrArg (fun x : BitVec (width b) => x.getLsbD i.val) h
  by_cases hj : j.val < 2
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp [Line.eval,duplicate,Cell.eval,Tap.eval,encode,he]
  · simp [Line.eval,duplicate,Cell.eval,Tap.eval,encode,hj]

structure Slice (b : ℕ) where
  code : Code 7 (width b)
  out : Bool

def stagePrice (b i : ℕ) := stageDepth b i * (7*width b)

def Slice.Valid (i : ℕ) (src : Bool) (q : Slice b) :=
  q.code.length ≤ stagePrice b i ∧
    ∀ (s : ClockIn b) (m : Memory b), Loaded s src m →
      Loaded s q.out (q.code.run m) ∧
      (wordAt (q.code.run m q.out) 1).toNat = Comparison.integerThreshold b s.val i

/-- One fixed list of one-bit writes works on every in-range clock and
every initial value of both buffers outside the clock input. -/
theorem serial_stage (b i : ℕ) (src : Bool) : ∃ q : Slice b, q.Valid i src := by
  obtain ⟨p,hp,he⟩ := (Net.stage b i).compile
  obtain ⟨q,out,hq,hr⟩ := Program.serial (duplicate b :: p) src
  refine ⟨⟨q,out⟩,?_,?_⟩
  · apply hq.trans_le
    exact Nat.mul_le_mul_right _ (by rw [List.length_cons]; unfold stageDepth; omega)
  · intro s m hm
    have h : q.run m out = encode 7 [clock b,threshold b i] s := by
      rw [hr]
      change p.run ((duplicate b).eval (m src)) = _
      rw [duplicate_eq s hm,he]
    change wordAt (q.run m out) 0 = clock b s ∧
      (wordAt (q.run m out) 1).toNat = Comparison.integerThreshold b s.val i
    rw [h]
    constructor
    · exact wordAt_encode (j := 0) (by decide) (by simp) s
    · have h₁ : wordAt (encode 7 [clock b,threshold b i] s) 1 = threshold b i s :=
        wordAt_encode (j := 1) (by decide) (by simp) s
      rw [h₁,threshold_val]

end PathPrinting.Bits
