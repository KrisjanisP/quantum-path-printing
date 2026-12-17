module

public import PathPrinting.ArborPulseFlow
public import PathPrinting.BitAssembly

@[expose] public section
namespace PathPrinting.Bits

/-- The square/shift in `immediate.step`, on every input word. -/
theorem Net.square_word (b : ℕ) :
    Net 6 (roundDepth b) [(id : Word (BitVec (width b)) (width b))]
      [fun x => (x*x) >>> b] := by
  let x : Word (BitVec (width b)) (width b) := id
  let a : Word (BitVec (width b)) (width b) := fun s => x s * x s
  have h₀ : Net 6 1 [x] [x,x] := .layer (by simp) (by simp) (.copy (by simp))
  have h₁ := Net.times (width_pos b) x x
  have h₂ : Net 6 1 [a] [fun s => a s >>> b] :=
    .layer (by simp) (by simp) (.cons (Emit.right (x := a) (by simp) b) .nil)
  exact ((h₀.seq h₁).seq h₂).more (by unfold roundDepth; nlinarith)

/-- The quotient in the emission branch of `immediate.step`, for any
word whose actual, possibly wrapped denominator is positive. -/
theorem Net.finish_word (b : ℕ) :
    let x : Word {v : BitVec (width b) // 0 < (base b+v).toNat} (width b) := Subtype.val
    Net 6 (roundDepth b) [x] [fun s => (x s <<< b) / (base b + x s)] := by
  let w := width b
  let S := {v : BitVec w // 0 < (base b+v).toNat}
  let x : Word S w := Subtype.val
  let a : Word S w := fun _ => base b
  let n : Word S w := fun s => x s <<< b
  let d : Word S w := fun s => a s + x s
  have h₀ : Net 6 1 [x] [a,x,n] :=
    .layer (by simp) (by simp) (.cons (.const _) (.cons (.copy (by simp))
      (.cons (Emit.left (x := x) (by simp) b) .nil)))
  have h₁ : Net 6 (w+2) [a,x,n] [d,n] :=
    ((Net.add (width_pos b) a x).frame [n]).widen (by simp)
  have h₂ : Net 6 1 [d,n] [n,d] := .layer (by simp) (by simp) (.copy (by simp))
  have hd (s : S) : 0 < d s := BitVec.lt_def.mpr s.property
  exact (((h₀.seq h₁).seq h₂).seq
    (Net.quotient (width_pos b) n d hd)).more (by dsimp [w,roundDepth]; nlinarith)

namespace immediate

/-- Canonical live buffer for a single word: slot zero carries `x`, and
the other five slots in this buffer are zero. -/
def wordBuffer {b : ℕ} (x : BitVec (width b)) : Buffer 6 (width b) :=
  encode 6 [id] x

/-- Decode a word in the six-slot arithmetic buffer. This is a specification
readout, not another register or an instruction. -/
def wordAt {b : ℕ} (a : Buffer 6 (width b)) (j : Fin 6) : BitVec (width b) :=
  (BitVec.iunfoldr (fun i _ => ((), a (j,i))) ()).2

theorem wordAt_bit {b : ℕ} (a : Buffer 6 (width b)) (j : Fin 6) (i : Fin (width b)) :
    (wordAt a j).getLsbD i.val = a (j,i) :=
  BitVec.iunfoldr_getLsbD (f := fun i _ => ((),a (j,i))) (fun _ => ()) i (fun _ => rfl)

theorem wordAt_wordBuffer {b : ℕ} (x : BitVec (width b)) :
    wordAt (wordBuffer x) 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordAt_bit _ _ (⟨i,hi⟩ : Fin (width b))]
  rfl

private theorem encode_word {S : Type} {b : ℕ} (x : Word S (width b)) (s : S) :
    encode 6 [x] s = wordBuffer (x s) := by
  funext ⟨j,i⟩
  by_cases hj : j.val = 0 <;> simp [encode, wordBuffer, hj]

/-- For either source parity, the code is a fixed list of one-bit writes.
Only the selected source buffer must be `wordBuffer x`: the other buffer
can be completely dirty. The output buffer is canonical again; no
preservation condition is imposed on the other buffer. -/
def ArithmeticSpec {b : ℕ} (q : Block 6 (width b))
    (valid : BitVec (width b) → Prop) (f : BitVec (width b) → BitVec (width b)) : Prop :=
  (∀ src, (q.code src).length = roundDepth b * 6 * width b) ∧
    ∀ x, valid x → ∀ (src : Bool) (m : Duo 6 (width b)), m src = wordBuffer x →
      (q.code src).run m (q.out src) = wordBuffer (f x)

theorem ArithmeticSpec.word {b : ℕ} {q : Block 6 (width b)} {valid f}
    (h : ArithmeticSpec q valid f) {x : BitVec (width b)} (hx : valid x)
    {src : Bool} {m : Duo 6 (width b)} (hm : m src = wordBuffer x) :
    wordAt ((q.code src).run m (q.out src)) 0 = f x := by
  rw [h.2 x hx src m hm, wordAt_wordBuffer]

private theorem exactArithmetic {S : Type} {b : ℕ} {x y : Word S (width b)}
    (h : Net 6 (roundDepth b) [x] [y]) {valid f}
    (repr : ∀ a, valid a → ∃ s, x s = a ∧ y s = f a) :
    ∃ q, ArithmeticSpec q valid f := by
  obtain ⟨q,hcost,hrun⟩ := h.exact_block
  refine ⟨q, fun src => ?_, fun a ha src m hm => ?_⟩
  · simpa only [Block.cost, Nat.mul_assoc] using hcost (src, fun _ _ => false)
  · obtain ⟨s,hx,hy⟩ := repr a ha
    have hinput : live (src,m) = encode 6 [x] s := by
      change m src = _
      rw [encode_word,hx,hm]
    have hout := hrun s (src,m) hinput
    change (q.code src).run m (q.out src) = _ at hout
    rwa [encode_word,hy] at hout

/-- The three blocks are chosen for the precision `b` alone, before
the clock, power index, input word, or workspace is known. This is
nonuniform existence, not an algorithm for generating their code. -/
theorem arithmetic_blocks (b : ℕ) :
    ∃ qi qs qf : Block 6 (width b),
      ArithmeticSpec qi (fun x => 2 ≤ x.toNat ∧ x.toNat ≤ 2^b)
        (fun x => ((x-1) <<< b) / x) ∧
      ArithmeticSpec qs (fun _ => True) (fun x => (x*x) >>> b) ∧
      ArithmeticSpec qf (fun x => 0 < (base b+x).toNat)
        (fun x => (x <<< b) / (base b+x)) := by
  obtain ⟨qi,hi⟩ := exactArithmetic (Net.initial b)
    (valid := fun x => 2 ≤ x.toNat ∧ x.toNat ≤ 2^b)
    (f := fun x => ((x-1) <<< b) / x) (by
      intro x hx
      let s : ClockIn b := ⟨x.toNat,hx⟩
      have he : clock b s = x := by
        apply BitVec.eq_of_toNat_eq
        exact clock_val b s
      exact ⟨s,he,by simp only [initPower,he]⟩)
  obtain ⟨qs,hs⟩ := exactArithmetic (Net.square_word b)
    (valid := fun _ => True) (f := fun x => (x*x) >>> b)
    (fun x _ => ⟨x,rfl,rfl⟩)
  obtain ⟨qf,hf⟩ := exactArithmetic (Net.finish_word b)
    (valid := fun x => 0 < (base b+x).toNat)
    (f := fun x => (x <<< b) / (base b+x)) (fun x hx => ⟨⟨x,hx⟩,rfl,rfl⟩)
  exact ⟨qi,qs,qf,hi,hs,hf⟩

theorem roll_denom_pos {b : ℕ} (s : ClockIn b) (i : ℕ) :
    0 < (base b + roll s i).toNat := by
  rw [roll_eq]
  exact BitVec.lt_def.mp (denom_pos b i s)

theorem ArithmeticSpec.initPower {b : ℕ} {q : Block 6 (width b)}
    (h : ArithmeticSpec q (fun x => 2 ≤ x.toNat ∧ x.toNat ≤ 2^b)
      (fun x => ((x-1) <<< b) / x))
    (s : ClockIn b) {src : Bool} {m : Duo 6 (width b)}
    (hm : m src = wordBuffer (clock b s)) :
    wordAt ((q.code src).run m (q.out src)) 0 = Bits.initPower b s :=
  h.word (by rw [clock_val]; exact s.property) hm

theorem ArithmeticSpec.roll_succ {b : ℕ} {q : Block 6 (width b)}
    (h : ArithmeticSpec q (fun _ => True) (fun x => (x*x) >>> b))
    (s : ClockIn b) (i : ℕ) {src : Bool} {m : Duo 6 (width b)}
    (hm : m src = wordBuffer (roll s i)) :
    wordAt ((q.code src).run m (q.out src)) 0 = roll s (i+1) := by
  rw [h.word trivial hm]
  conv_rhs => rw [roll, Function.iterate_succ_apply']
  rfl

theorem ArithmeticSpec.threshold {b : ℕ} {q : Block 6 (width b)}
    (h : ArithmeticSpec q (fun x => 0 < (base b+x).toNat)
      (fun x => (x <<< b) / (base b+x)))
    (s : ClockIn b) (i : ℕ) {src : Bool} {m : Duo 6 (width b)}
    (hm : m src = wordBuffer (roll s i)) :
    wordAt ((q.code src).run m (q.out src)) 0 = Bits.threshold b i s := by
  rw [h.word (roll_denom_pos s i) hm, roll_eq]
  rfl

end immediate
end PathPrinting.Bits
