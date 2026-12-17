module

public import PathPrinting.ArborRowPower
public import PathPrinting.ArborRowCursor
public import PathPrinting.ArborShifts

@[expose] public section
namespace PathPrinting.Bits
open immediate

namespace Schedule

variable {b : ℕ}

private theorem indexed_word {S : Type} (x : Word S (width b)) (s : S) :
    encode 6 [x] s = wordBuffer (x s) := by
  funext ⟨j,i⟩
  by_cases hj : j.val = 0 <;> simp [encode,wordBuffer,hj]

theorem arithmetic {p : Schedule (width b)} (hp : p.len ≤ roundDepth b)
    {valid : BitVec (width b) → Prop} {f : BitVec (width b) → BitVec (width b)}
    (h : ∀ x, valid x → p.Runs [fun _ : Unit => x] [fun _ => f x]) :
    ArithmeticSpec (p.block (roundDepth b)) valid f := by
  refine ⟨p.block_len hp,fun x hx src m hm => ?_⟩
  have hr := block_runs (h x hx) (roundDepth b) () src m (by rw [indexed_word]; exact hm)
  rwa [indexed_word] at hr

theorem initial_spec (b : ℕ) :
    ArithmeticSpec ((initial b).block (roundDepth b))
      (fun x => 2 ≤ x.toNat ∧ x.toNat ≤ 2^b) (fun x => ((x-1) <<< b) / x) := by
  apply arithmetic (initial_len b)
  intro x hx
  exact initial_runs b (fun _ : Unit => x) (fun _ => BitVec.lt_def.mpr (by simp; omega))

theorem square_spec (b : ℕ) :
    ArithmeticSpec ((square b).block (roundDepth b)) (fun _ => True) (fun x => (x*x) >>> b) :=
  arithmetic (square_len b) (fun x _ => square_runs b (fun _ : Unit => x))

theorem finish_spec (b : ℕ) :
    ArithmeticSpec ((finish b).block (roundDepth b))
      (fun x => 0 < (base b+x).toNat) (fun x => (x <<< b) / (base b+x)) :=
  arithmetic (finish_len b) (fun x hx =>
    finish_runs b (fun _ : Unit => x) (fun _ => BitVec.lt_def.mpr hx))

end Schedule

/-- The family is chosen by arithmetic on the precision. `block` specifies
the list of instructions and `Schedule.dispatch` produces any one of them. -/
def immediate.indexed (b : ℕ) : Engine b where
  initBlock := (Schedule.initial b).block (roundDepth b)
  squareBlock := (Schedule.square b).block (roundDepth b)
  finishBlock := (Schedule.finish b).block (roundDepth b)
  init_spec := Schedule.initial_spec b
  square_spec := Schedule.square_spec b
  finish_spec := Schedule.finish_spec b

theorem immediate.indexed_get (b : ℕ) (src : Bool) (k : ℕ) :
    (Schedule.initial b).dispatch (roundDepth b) src k = ((indexed b).initBlock.code src)[k]? ∧
    (Schedule.square b).dispatch (roundDepth b) src k = ((indexed b).squareBlock.code src)[k]? ∧
    (Schedule.finish b).dispatch (roundDepth b) src k = ((indexed b).finishBlock.code src)[k]? :=
  ⟨Schedule.dispatch_eq _ (Schedule.initial_len b) src k,
    Schedule.dispatch_eq _ (Schedule.square_len b) src k,
    Schedule.dispatch_eq _ (Schedule.finish_len b) src k⟩

end PathPrinting.Bits
