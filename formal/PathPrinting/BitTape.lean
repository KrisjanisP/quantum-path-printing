module

public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace PathPrinting.Bits

/- A word is a bundle of signals over the same possible inputs S.
An instruction may use constants and fixed taps only. The quantifiers
in Wire and Gate choose their sources *before* the input s is known. -/
abbrev Word (S : Type) (w : ℕ) := S → BitVec w
abbrev Bank (S : Type) (w : ℕ) := List (Word S w)

variable {S : Type} {w d t : ℕ} {A B C : Bank S w}
  {x y : Word S w} {u v z : S → Bool}

inductive Wire (A : Bank S w) : (S → Bool) → Prop
  | const (a : Bool) : Wire A (fun _ => a)
  | read (x : Word S w) (h : x ∈ A) (i : ℕ) (hi : i < w) :
      Wire A (fun s => (x s).getLsbD i)

theorem Wire.bit (hx : x ∈ A) (i : ℕ) : Wire A (fun s => (x s).getLsbD i) := by
  by_cases hi : i < w
  · exact .read x hx i hi
  · simp only [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hi)]
    exact .const false

theorem Wire.mono (h : Wire A u) (hab : A ⊆ B) : Wire B u := by
  cases h with
  | const a => exact .const a
  | read x hx i hi => exact .read x (hab hx) i hi

inductive Gate (A : Bank S w) : (S → Bool) → Prop
  | tri {u v z : S → Bool} (hu : Wire A u) (hv : Wire A v) (hz : Wire A z)
      (f : Bool → Bool → Bool → Bool) : Gate A (fun s => f (u s) (v s) (z s))

theorem Gate.two (hu : Wire A u) (hv : Wire A v) (f : Bool → Bool → Bool) :
    Gate A (fun s => f (u s) (v s)) :=
  .tri hu hv (.const false) (fun a b _ => f a b)

theorem Gate.one (hu : Wire A u) (f : Bool → Bool) : Gate A (fun s => f (u s)) :=
  .two hu (.const false) (fun a _ => f a)

theorem Wire.gate (h : Wire A u) : Gate A u := .one h id

theorem Gate.mono (h : Gate A u) (hab : A ⊆ B) : Gate B u := by
  cases h with
  | tri hu hv hz f => exact .tri (hu.mono hab) (hv.mono hab) (hz.mono hab) f

def Emit (A : Bank S w) (x : Word S w) :=
  ∀ i, i < w → Gate A (fun s => (x s).getLsbD i)

theorem Emit.copy (hx : x ∈ A) : Emit A x := fun i _ => (Wire.bit hx i).gate

theorem Emit.const (a : BitVec w) : Emit A (fun _ => a) :=
  fun _ _ => (Wire.const _).gate

theorem Emit.mono (h : Emit A x) (hab : A ⊆ B) : Emit B x :=
  fun i hi => (h i hi).mono hab

def Layer (A B : Bank S w) := ∀ x ∈ B, Emit A x

theorem Layer.nil : Layer A [] := by simp [Layer]

theorem Layer.cons (hx : Emit A x) (h : Layer A B) : Layer A (x :: B) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

theorem Layer.copy (h : B ⊆ A) : Layer A B := fun _ hx => Emit.copy (h hx)

/-- At most d live words in each of two buffers and at most t layers.
There is a Boolean operation even for a copy or a constant. -/
inductive Net (d : ℕ) : ℕ → Bank S w → Bank S w → Prop
  | pass {A : Bank S w} (ha : A.length ≤ d) : Net d 0 A A
  | layer {A B : Bank S w} (ha : A.length ≤ d) (hb : B.length ≤ d)
      (h : Layer A B) : Net d 1 A B
  | seq {A B C : Bank S w} {m n : ℕ} (p : Net d m A B) (q : Net d n B C) :
      Net d (m+n) A C
  | more {A B : Bank S w} {m n : ℕ} (p : Net d m A B) (h : m ≤ n) : Net d n A B

theorem Net.widen (p : Net d t A B) {e : ℕ} (h : d ≤ e) : Net e t A B := by
  induction p with
  | pass ha => exact .pass (ha.trans h)
  | layer ha hb h' => exact .layer (ha.trans h) (hb.trans h) h'
  | seq _ _ ih jh => exact .seq ih jh
  | more _ h' ih => exact .more ih h'

/-- Keep a context through the entire computation, allocating and
copying its words in every layer. -/
theorem Net.frame (p : Net d t A B) (R : Bank S w) :
    Net (d+R.length) t (A ++ R) (B ++ R) := by
  induction p with
  | pass ha => exact .pass (by simp; omega)
  | layer ha hb h =>
    apply Net.layer (by simp; omega) (by simp; omega)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (h x hx).mono (List.subset_append_left _ _)
    · exact Emit.copy (List.mem_append_right _ hx)
  | seq _ _ ih jh => exact .seq ih jh
  | more _ h ih => exact .more ih h

def flag (w : ℕ) (u : S → Bool) : Word S w :=
  fun s => BitVec.setWidth w (BitVec.ofBool (u s))

theorem Wire.flag (hw : 0 < w) (h : Bits.flag w u ∈ A) : Wire A u := by
  simpa [Bits.flag,BitVec.getLsbD_setWidth,hw] using Wire.bit h 0

theorem Emit.flag (h : Gate A u) : Emit A (Bits.flag w u) := by
  intro i hi
  by_cases he : i = 0
  · subst i
    simpa [Bits.flag,BitVec.getLsbD_setWidth,hi] using h
  · simp only [Bits.flag,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBool,
      he,decide_false,Bool.false_and,Bool.and_false]
    exact (Wire.const false).gate

theorem Emit.inv (h : x ∈ A) : Emit A (fun s => ~~~(x s)) := by
  intro i hi
  simp only [BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  exact .one (Wire.bit h i) Bool.not

end PathPrinting.Bits
