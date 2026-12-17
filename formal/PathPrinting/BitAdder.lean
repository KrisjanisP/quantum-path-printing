module

public import PathPrinting.BitPanel

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

def constantCell (b : Bool) : Cell d w :=
  ⟨.const b, .const false, .const false, fun a _ _ => a⟩

def rippleInit (dst carry : ℕ) (sub : Bool) : Line d w :=
  fun (j, i) =>
    if j.val = dst then constantCell false
    else if j.val = carry then lowBit (constantCell sub) i.val
    else takeBit j.val i.val

def rippleGate (x y carry p : ℕ) (sub : Bool)
    (f : Bool → Bool → Bool → Bool) : Cell d w :=
  ⟨atBit x p, atBit y p, atBit carry 0, fun a b c => f a (if sub then !b else b) c⟩

def rippleStep (x y dst carry : ℕ) (sub : Bool) (p : ℕ) : Line d w :=
  fun (j, i) =>
    if j.val = dst ∧ i.val = p then
      rippleGate x y carry p sub (fun a b c => a ^^ (b ^^ c))
    else if j.val = carry then lowBit (rippleGate x y carry p sub Bool.atLeastTwo) i.val
    else takeBit j.val i.val

def ripplePrefix (x y dst carry : ℕ) (sub : Bool) (p : ℕ) : Program d w :=
  rippleInit dst carry sub :: (List.range p).map (rippleStep x y dst carry sub)

/-- Initialize the outputs, then scan from the least to the most significant
bit. Each parallel line has `d*w` cells with at most three input taps each.
An out-of-range source address reads as zero. -/
def ripple (d w x y dst carry : ℕ) (sub : Bool) : Program d w :=
  ripplePrefix x y dst carry sub w

theorem ripple_length (d w x y dst carry : ℕ) (sub : Bool) :
    (ripple d w x y dst carry sub).length = w+1 := by
  simp [ripple, ripplePrefix]

private theorem outside_chunk (a : Buffer d w) {j : ℕ} (hj : ¬ j < d) :
    chunk a j = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← tap_at]
  simp [atBit, hj, Tap.eval]

private theorem kept_chunk (l : Line d w) (a : Buffer d w) (j : ℕ)
    (h : ∀ (hj : j < d) (i : Fin w), l (⟨j,hj⟩,i) = takeBit j i.val) :
    chunk (l.eval a) j = chunk a j := by
  by_cases hj : j < d
  · apply chunk_line l a hj
    intro i
    rw [h hj i, takeBit_eval]
  · rw [outside_chunk _ hj, outside_chunk _ hj]

private theorem rippleGate_eval (a : Buffer d w) (x y carry : ℕ) {p : ℕ} (hp : p < w)
    (sub : Bool) (f : Bool → Bool → Bool → Bool) :
    (rippleGate x y carry p sub f).eval a =
      f ((chunk a x).getLsbD p)
        ((if sub then ~~~(chunk a y) else chunk a y).getLsbD p)
        ((chunk a carry).getLsbD 0) := by
  cases sub <;> simp [rippleGate, Cell.eval, tap_at, hp]

private theorem ripplePrefix_run {x y dst carry : ℕ}
    (hw : 0 < w) (hd : dst < d) (hc : carry < d) (hne : dst ≠ carry)
    (hx : x ≠ dst) (hx' : x ≠ carry) (hy : y ≠ dst) (hy' : y ≠ carry)
    (sub : Bool) (a : Buffer d w) (p : ℕ) (hp : p ≤ w) :
    let b := Program.run (ripplePrefix x y dst carry sub p) a
    let X := chunk a x
    let Y := if sub then ~~~(chunk a y) else chunk a y
    (∀ i, i < p → (chunk b dst).getLsbD i =
      (X + Y + oneBit w sub).getLsbD i) ∧
    chunk b carry = oneBit w (BitVec.carry p X Y sub) ∧
    ∀ j, j ≠ dst → j ≠ carry → chunk b j = chunk a j := by
  dsimp only
  induction p with
  | zero =>
    change (∀ i, i < 0 → _) ∧ chunk ((rippleInit dst carry sub).eval a) carry = _ ∧
      ∀ j, j ≠ dst → j ≠ carry → chunk ((rippleInit dst carry sub).eval a) j = chunk a j
    refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim, ?_, ?_⟩
    · apply chunk_line (rippleInit dst carry sub) a hc
      intro i
      simpa [rippleInit, hne.symm, constantCell, Cell.eval, Tap.eval] using
        (lowBit_eval a (constantCell sub) i)
    · intro j hj hk
      apply kept_chunk
      intro hj' i
      simp [rippleInit, hj, hk]
  | succ p ih =>
    obtain ⟨hs, hcarry, hkeep⟩ := ih (by omega)
    have hlt : p < w := by omega
    let b := Program.run (ripplePrefix x y dst carry sub p) a
    let l : Line d w := rippleStep x y dst carry sub p
    have hr : Program.run (ripplePrefix x y dst carry sub (p+1)) a = l.eval b := by
      rw [show ripplePrefix x y dst carry sub (p+1) =
          (ripplePrefix x y dst carry sub p : Program d w) ++ [l] by
        simp [ripplePrefix, List.range_succ, l]]
      simp [Program.run, List.foldl_append, b]
    have hzero : (chunk b carry).getLsbD 0 =
        BitVec.carry p (chunk a x) (if sub then ~~~(chunk a y) else chunk a y) sub := by
      rw [hcarry, oneBit_zero hw]
    have hgate (f : Bool → Bool → Bool → Bool) :
        (rippleGate x y carry p sub f).eval b =
          f ((chunk a x).getLsbD p)
            ((if sub then ~~~(chunk a y) else chunk a y).getLsbD p)
            (BitVec.carry p (chunk a x) (if sub then ~~~(chunk a y) else chunk a y) sub) := by
      rw [rippleGate_eval b x y carry hlt, hzero, hkeep x hx hx', hkeep y hy hy']
    rw [hr]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hiw : i < w := by omega
      rw [chunk_bit _ hd (⟨i,hiw⟩ : Fin w)]
      change (l (⟨dst,hd⟩,⟨i,hiw⟩)).eval b = _
      by_cases hip : i = p
      · subst i
        -- The new sum bit uses the carry from the previous line.
        simp only [l, rippleStep, eq_self, and_self, ite_true]
        rw [hgate]
        exact (BitVec.getLsbD_add_add_bool hlt _ _ _).symm
      · simpa [l, rippleStep, hip, hne, takeBit_eval] using hs i (by omega)
    · apply chunk_line l b hc
      intro i
      simp only [l, rippleStep, hne.symm, false_and, ite_false, eq_self, ite_true]
      rw [lowBit_eval, hgate, BitVec.carry_succ]
    · intro j hj hk
      rw [← hkeep j hj hk]
      apply kept_chunk
      intro hj' i
      simp [l, rippleStep, hj, hk]

theorem ripple_run {d w x y dst carry : ℕ} (hw : 0 < w) (hd : dst < d)
    (hc : carry < d) (hne : dst ≠ carry) (hx : x ≠ dst) (hx' : x ≠ carry)
    (hy : y ≠ dst) (hy' : y ≠ carry) (sub : Bool) (a : Buffer d w) :
    let b := Program.run (ripple d w x y dst carry sub) a
    let X := chunk a x
    let Y := chunk a y
    chunk b dst = (if sub then X - Y else X + Y) ∧
    chunk b carry = oneBit w (if sub then Y.ule X else BitVec.carry w X Y false) ∧
    ∀ j, j < d → j ≠ dst → j ≠ carry → chunk b j = chunk a j := by
  obtain ⟨hs, hc', hk⟩ := ripplePrefix_run hw hd hc hne hx hx' hy hy' sub a w (Nat.le_refl w)
  have hsum : chunk (Program.run (ripple d w x y dst carry sub) a) dst =
      chunk a x + (if sub then ~~~(chunk a y) else chunk a y) + oneBit w sub :=
    BitVec.eq_of_getLsbD_eq hs
  refine ⟨?_, ?_, fun j _ => hk j⟩
  · rw [hsum]
    cases sub <;>
      simp [oneBit, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
        BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1), BitVec.add_assoc]
  · cases sub <;> simpa [ripple, BitVec.ule_eq_carry] using hc'

end PathPrinting.Bits
