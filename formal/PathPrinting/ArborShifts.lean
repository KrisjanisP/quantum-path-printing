module

public import PathPrinting.ArborArithmetic
public import PathPrinting.ArborPulseIndex

@[expose] public section
namespace PathPrinting.Bits.immediate

/-- Fixed arithmetic code for one precision. The clock and stage count
are inputs to execution, not parameters of this code. -/
structure Engine (b : ℕ) where
  initBlock : Block 6 (width b)
  squareBlock : Block 6 (width b)
  finishBlock : Block 6 (width b)
  init_spec : ArithmeticSpec initBlock (fun x => 2 ≤ x.toNat ∧ x.toNat ≤ 2^b)
    (fun x => ((x-1) <<< b) / x)
  square_spec : ArithmeticSpec squareBlock (fun _ => True) (fun x => (x*x) >>> b)
  finish_spec : ArithmeticSpec finishBlock (fun x => 0 < (base b+x).toNat)
    (fun x => (x <<< b) / (base b+x))

theorem engine (b : ℕ) : Nonempty (Engine b) := by
  obtain ⟨qi,qs,qf,hi,hs,hf⟩ := arithmetic_blocks b
  exact ⟨⟨qi,qs,qf,hi,hs,hf⟩⟩

variable {b : ℕ}

/-- Reset writes constants to the false buffer and does not read the
old contents of either buffer. The previous live parity is irrelevant. -/
def resetCode (s : ClockIn b) : Code 6 (width b) :=
  (bootLine (wordBuffer (clock b s))).issue true

def resetDeck (s : ClockIn b) (a : Deck 6 (width b)) : Deck 6 (width b) :=
  (false, (resetCode s).run a.2)

theorem resetCode_length (s : ClockIn b) : (resetCode s).length = 6 * width b :=
  (bootLine (wordBuffer (clock b s))).issue_length true

theorem resetDeck_live (s : ClockIn b) (a : Deck 6 (width b)) :
    live (resetDeck s a) = wordBuffer (clock b s) :=
  (bootLine (wordBuffer (clock b s))).issue_run true a.2

def Engine.initialize (e : Engine b) (s : ClockIn b) (a : Deck 6 (width b)) :
    Deck 6 (width b) :=
  e.initBlock.fire (resetDeck s a)

theorem Engine.initialize_live (e : Engine b) (s : ClockIn b) (a : Deck 6 (width b)) :
    live (e.initialize s a) = wordBuffer (initPower b s) := by
  have hr : 2 ≤ (clock b s).toNat ∧ (clock b s).toNat ≤ 2^b := by
    rw [clock_val]
    exact s.property
  exact e.init_spec.2 (clock b s) hr false (resetDeck s a).2 (resetDeck_live s a)

def Engine.squares (e : Engine b) (i : ℕ) (a : Deck 6 (width b)) : Deck 6 (width b) :=
  (e.squareBlock.fire)^[i] a

theorem Engine.squares_live (e : Engine b) (s : ClockIn b) (i : ℕ) (a : Deck 6 (width b)) :
    live (e.squares i (e.initialize s a)) = wordBuffer (roll s i) := by
  induction i with
  | zero => exact e.initialize_live s a
  | succ i ih =>
    unfold squares
    rw [Function.iterate_succ_apply']
    let c := e.squares i (e.initialize s a)
    change live (e.squareBlock.fire c) = wordBuffer (roll s (i+1))
    have h := e.square_spec.2 (roll s i) trivial c.1 c.2 ih
    change live (e.squareBlock.fire c) = _ at h
    rw [h]
    simp only [roll_eq, power]

/-- A stage uses only the deck: reset and initialize, fire `i` squares,
then fire the divider. The divider's output deck becomes the next stage's
dirty input. -/
def Engine.stage (e : Engine b) (s : ClockIn b) (i : ℕ) (a : Deck 6 (width b)) :
    Deck 6 (width b) :=
  e.finishBlock.fire (e.squares i (e.initialize s a))

theorem Engine.stage_word (e : Engine b) (s : ClockIn b) (i : ℕ) (a : Deck 6 (width b)) :
    wordAt (live (e.stage s i a)) 0 = Bits.threshold b i s :=
  e.finish_spec.threshold s i (e.squares_live s i a)

def fireBilled (q : Block 6 (width b)) (v : Deck 6 (width b) × ℕ) :
    Deck 6 (width b) × ℕ :=
  (q.fire v.1, v.2 + q.cost v.1)

private theorem fireBilled_iterate (q : Block 6 (width b)) (n : ℕ)
    (v : Deck 6 (width b) × ℕ) (C : ℕ) (hc : ∀ a, q.cost a = C) :
    (fireBilled q)^[n] v = ((q.fire)^[n] v.1, v.2 + n*C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, fireBilled, hc, Nat.succ_mul, Nat.add_assoc]

/-- Proof observer: charge the actual reset code and the actual cost of
each block on its input deck. The arithmetic stage itself carries no bill. -/
def Engine.stageBilled (e : Engine b) (s : ClockIn b) (i : ℕ) (a : Deck 6 (width b)) :
    Deck 6 (width b) × ℕ :=
  fireBilled e.finishBlock
    ((fireBilled e.squareBlock)^[i]
      (fireBilled e.initBlock (resetDeck s a, (resetCode s).length)))

theorem Engine.stageBilled_deck (e : Engine b) (s : ClockIn b) (i : ℕ)
    (a : Deck 6 (width b)) : (e.stageBilled s i a).1 = e.stage s i a := by
  unfold stageBilled
  rw [fireBilled_iterate _ _ _ _ (fun v => e.square_spec.1 v.1)]
  rfl

theorem Engine.stageBilled_cost (e : Engine b) (s : ClockIn b) (i : ℕ)
    (a : Deck 6 (width b)) :
    (e.stageBilled s i a).2 = 6*width b + (i+2)*(roundDepth b*6*width b) := by
  unfold stageBilled
  rw [fireBilled_iterate _ _ _ _ (fun v => e.square_spec.1 v.1)]
  simp only [fireBilled, Block.cost, resetCode_length, e.init_spec.1, e.finish_spec.1]
  ring

/-- Tail-recursive proof observer. `rev` records previously seen emissions
in reverse and `cost` accumulates observed writes. Neither is arithmetic
workspace. The seven-slot slices are observations and are not executed or
charged by this six-slot arithmetic engine. -/
def Engine.observeFrom (e : Engine b) (s : ClockIn b) :
    ℕ → Deck 6 (width b) → List (ℕ × Slice b) → ℕ →
      Deck 6 (width b) × List (ℕ × Slice b) × ℕ
  | 0, a, rev, cost => (a, rev.reverse, cost)
  | i+1, a, rev, cost =>
    let v := e.stageBilled s i a
    e.observeFrom s i v.1 (block s (i,wordAt (live v.1) 0) :: rev) (cost+v.2)

def Engine.observe (e : Engine b) (s : ClockIn b) (k : ℕ) (a : Deck 6 (width b)) :
    Deck 6 (width b) × List (ℕ × Slice b) × ℕ :=
  e.observeFrom s k a [] 0

theorem Engine.observe_zero (e : Engine b) (s : ClockIn b) (a : Deck 6 (width b)) :
    e.observe s 0 a = (a,[],0) := rfl

private theorem Engine.observeFrom_trace (e : Engine b) (s : ClockIn b) (k : ℕ)
    (a : Deck 6 (width b)) (rev : List (ℕ × Slice b)) (cost : ℕ) :
    (e.observeFrom s k a rev cost).2.1 = rev.reverse ++ blocks (phases s k) := by
  induction k generalizing a rev cost with
  | zero => simp [observeFrom, phases, blocks]
  | succ i ih =>
    rw [observeFrom, ih, stageBilled_deck, stage_word, phases, blocks]
    simp [block, put_eq, List.reverse_cons, List.append_assoc]

theorem Engine.observe_trace (e : Engine b) (s : ClockIn b) (k : ℕ)
    (a : Deck 6 (width b)) :
    (e.observe s k a).2.1 = blocks (immediate s k).phases := by
  change (e.observeFrom s k a [] 0).2.1 = blocks (phases s k)
  simpa only [List.reverse_nil, List.nil_append] using
    e.observeFrom_trace s k a [] 0

private theorem Engine.observeFrom_cost_le (e : Engine b) (s : ClockIn b) (k : ℕ)
    (a : Deck 6 (width b)) (rev : List (ℕ × Slice b)) (cost : ℕ) :
    (e.observeFrom s k a rev cost).2.2 ≤ cost + k*(k+1)*(6*width b + roundDepth b*6*width b) := by
  induction k generalizing a rev cost with
  | zero => simp [observeFrom]
  | succ i ih =>
    simp only [observeFrom, stageBilled_cost]
    apply (ih _ _ _).trans
    let W := 6*width b
    let C := roundDepth b*6*width b
    change cost + (W + (i+2)*C) + i*(i+1)*(W+C) ≤ cost + (i+1)*(i+1+1)*(W+C)
    have hstage : W + (i+2)*C ≤ (2*(i+1))*(W+C) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right W (show 1 ≤ 2*(i+1) by omega))
        (Nat.mul_le_mul_right C (by omega))
    have hn : (i+1)*(i+1+1) = i*(i+1) + 2*(i+1) := by ring
    calc
      _ ≤ cost + (2*(i+1))*(W+C) + i*(i+1)*(W+C) :=
        Nat.add_le_add_right (Nat.add_le_add_left hstage _) _
      _ = _ := by
        rw [hn, Nat.add_mul (i*(i+1)) (2*(i+1)) (W+C)]
        ac_rfl

theorem Engine.observe_cost_le (e : Engine b) (s : ClockIn b) (k : ℕ)
    (a : Deck 6 (width b)) :
    (e.observe s k a).2.2 ≤ k*(k+1)*(6*width b + roundDepth b*6*width b) := by
  simpa only [observe, Nat.zero_add] using e.observeFrom_cost_le s k a [] 0

end PathPrinting.Bits.immediate
