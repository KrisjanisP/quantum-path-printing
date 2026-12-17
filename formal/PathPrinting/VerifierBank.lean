module

public import PathPrinting.ContestFeed

@[expose] public section
namespace PathPrinting.Electrical.Verifier
open SimpleGraph Paid

variable {V I S : Type} [DecidableEq V]

abbrev Bank (V : Type) (n : ℕ) := Option (V × Fin (n+1) × Bool × Bool)

def init (x : V) (n : ℕ) : Bank V n :=
  some (x, ⟨0, Nat.zero_lt_succ n⟩, false, false)

def unpack {n : ℕ} : Bank V n → State V
  | none => none
  | some (v,k,l,r) => some (v, ⟨k.val,l,r⟩)

def accept (read : Fetch V I) (e f : Sym2 V) {n : ℕ} :
    Bank V n → Arrow V I → Bank V n
  | none, _ => none
  | some (u,k,l,r), a =>
      if h : k.val < n ∧ u = a.src ∧ read a.src a.slot = some a.dst then
        some (a.dst, ⟨k.val+1, by omega⟩,
          l || decide (e = s(a.src,a.dst)), r || decide (f = s(a.src,a.dst)))
      else none

def close (y : V) {n : ℕ} (b : Bank V n) : Option Slip :=
  finish y (unpack b)

omit [DecidableEq V] in
theorem unpack_init (x : V) (n : ℕ) : unpack (init x n) = start x := rfl

theorem unpack_accept (read : Fetch V I) (e f : Sym2 V) {n : ℕ}
    (b : Bank V n) (a : Arrow V I) :
    unpack (accept read e f b a) = feed read e f n (unpack b) a := by
  rcases b with _ | ⟨u,k,l,r⟩
  · rfl
  · by_cases h : k.val < n ∧ u = a.src ∧ read a.src a.slot = some a.dst <;>
      simp [accept, unpack, feed, h]

theorem unpack_foldl (read : Fetch V I) (e f : Sym2 V) {n : ℕ}
    (l : List (Arrow V I)) (b : Bank V n) :
    unpack (l.foldl (accept read e f) b) =
      l.foldl (feed read e f n) (unpack b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, ih, unpack_accept]

noncomputable def boundedDry (step : Scribe (Arrow V I) S) (fuel : ℕ) (s : S) (m fee : ℕ)
    (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) : Paid (Option Slip) :=
  ((step.surcharge fee).consume (accept read e f) fuel s m (init x n)).send
    (fun z => z.bind (close y))

theorem boundedDry_eq (step : Scribe (Arrow V I) S) (fuel : ℕ) (s : S) (m fee : ℕ)
    (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) :
    boundedDry step fuel s m fee read x y e f n =
      Electrical.dry step fuel s m fee read x y e f n := by
  rw [boundedDry, Electrical.dry, Scribe.consume_eq, Scribe.consume_eq]
  simp only [Paid.send, PMF.map_comp]
  congr 1
  funext w
  rcases w with ⟨⟨b,l⟩,c⟩
  simp only [Function.comp_def]
  split <;> simp_all [close, unpack_foldl, unpack_init]

omit [DecidableEq V] in
theorem card_bank [Fintype V] (n u : ℕ) (hv : Fintype.card V ≤ 2^u)
    (hn : n+1 ≤ 2^u) : Fintype.card (Bank V n) ≤ 2^(2*u+3) := by
  simp only [Bank, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have hp : 2^(2*u+3) = 2^u * 2^u * 8 := by
    rw [show 2*u+3 = u+u+3 by omega, pow_add, pow_add]
    norm_num
  rw [hp]
  have hm : Fintype.card V * (n+1) ≤ 2^u * 2^u :=
    Nat.mul_le_mul hv hn
  have hpos : 0 < 2^u := pow_pos (by decide) _
  nlinarith

end PathPrinting.Electrical.Verifier
