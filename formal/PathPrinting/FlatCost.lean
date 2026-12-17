module

public import PathPrinting.Flat

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S : Type} {r : Flat P V S} {I : S → Prop}
  {bank credit : S → ℕ} {f : S → Output V} {x : S} {k m n : ℕ} {z : Page V}

theorem Checked.correct (h : Checked r I bank credit) (hv : Value r I f)
    (hi : I x) (hm : bank x ≤ m) (hk : 5 * bank x + credit x ≤ k) :
    Safe r k x m ∧ run r k x = f x := by
  induction k generalizing x m with
  | zero =>
    have hs := h x hi
    cases he : r x with
    | halt b w => simp [he, Sound] at hs; omega
    | go v w y => simp [he, Sound, Move] at hs; omega
    | ask p w ok next =>
      simp [he, Sound] at hs
      obtain ⟨i, hpi⟩ := p.support_nonempty
      have ht := hs.2 i hpi
      simp only [Move] at ht
      omega
  | succ k ih =>
    have hs := h x hi
    have hf := hv x hi
    cases he : r x with
    | halt b w =>
      simp only [he, Sound] at hs
      constructor
      · simpa [Safe, he] using hs.1.trans hm
      · simpa [run, he, act] using hf.symm
    | go v w y =>
      simp only [he, Sound, Move] at hs
      have hb : bank y ≤ m-w := by omega
      have hr : 5 * bank y + credit y ≤ k := by omega
      obtain ⟨hy, hyf⟩ := ih hs.1 hb hr
      constructor
      · simp [Safe, he, hy, show w ≤ m by omega]
      · simp only [run, he, act, hyf]
        simpa [he, act] using hf.symm
    | ask p w ok next =>
      simp only [he, Sound] at hs
      have ht : ∀ i ∈ p.support, Safe r k (next i) (m-w) ∧
          run r k (next i) = f (next i) := by
        intro i hp
        have hh := hs.2 i hp
        simp only [Move] at hh
        apply ih hh.1
        · omega
        · omega
      constructor
      · simp only [Safe, he]
        exact ⟨by omega, fun i hp => (ht i hp).1⟩
      · simp only [run, he, act]
        rw [hv x hi, he]
        simp only [act]
        apply Paid.seq_congr
        intro a j ha
        have hp : a ∈ p.support := (show a ∈ p.support ∧ w = j by
          simpa [ticket] using ha).1
        exact (ht a hp).2

theorem Checked.cost (h : Checked r I bank credit) (hi : I x)
    (t : Path r x z n) :
    z.2 ≤ bank x ∧ n ≤ 5*z.2 + credit x ∧ z.1.2.length ≤ n := by
  induction t with
  | halt he =>
    have hs := h _ hi
    simp only [he, Sound] at hs
    simp only [List.length_nil]
    omega
  | @go x y v w z n he t ih =>
    have hs := h x hi
    simp only [he, Sound, Move] at hs
    have ht := ih hs.1
    have hv : v.toList.length ≤ 1 := by cases v <;> simp
    simp only [keep, List.length_append]
    omega
  | @ask Y x w z n p ok next i he hp t ih =>
    have hs := h x hi
    simp only [he, Sound] at hs
    have hm := hs.2 i hp
    simp only [Move] at hm
    have ht := ih hm.1
    change w + z.2 ≤ bank x ∧ n + 1 ≤ 5 * (w + z.2) + credit x ∧
      z.1.2.length ≤ n + 1
    omega

end PathPrinting.Flat
