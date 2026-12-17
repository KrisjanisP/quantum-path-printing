module

public import PathPrinting.Frame
public import PathPrinting.Payload

@[expose] public section

namespace PathPrinting.Forest.Frame

open Direction

variable {r L : ℕ}

inductive Chain (w M : ℕ) : List (Frame r L) → ℕ → Prop
  | start (hM : 0 < M) : Chain w M [] M
  | skip {s d rem} (hs : Chain w M s d) (hr : rem < 2^w) :
      Chain w M (⟨rem, none⟩ :: s) d
  | save {s d rem b} (hs : Chain w M s d) (hr : rem < 2^w)
      (a : Code r L) (hk : a.index < 2^r) (hb : 0 < b)
      (hpay : 2^a.index.size * b^2 ≤ 2^45*d^2) :
      Chain w M (⟨rem, some a⟩ :: s) b

variable {w M d : ℕ} {s : List (Frame r L)}

theorem Chain.read (h : Chain w M s d) (xs : List Bool) :
    Frame.read r L w s.length (bits w s ++ xs) = some (s, xs) := by
  apply read_bits
  induction h with
  | start => simp
  | skip hs hr ih => simpa [Fits] using ⟨hr, ih⟩
  | save hs hr a hk hb hpay ih => simpa [Fits] using ⟨⟨hr, hk⟩, ih⟩

private theorem telescope_step (w M d b : ℕ) (s : List (Frame r L))
    (a : Frame r L) (k : ℕ)
    (hlen : (pack w a).length ≤ w+1+metaBits r L+k)
    (hpay : 2^k*b^2 ≤ 2^45*d^2)
    (ih : 2^(bits w s).length*d^2 ≤
      2^((w+1+metaBits r L+45)*s.length)*M^2) :
    2^(bits w (a :: s)).length*b^2 ≤
      2^((w+1+metaBits r L+45)*(a :: s).length)*M^2 := by
  let c := w+1+metaBits r L
  have hp : 2^(pack w a).length ≤ 2^(c+k) := Nat.pow_le_pow_right (by decide) hlen
  simp only [bits, List.flatMap_cons, List.length_append, List.length_cons]
  change 2^((pack w a).length + (bits w s).length)*b^2 ≤
    2^((c+45)*(s.length+1))*M^2
  rw [pow_add, Nat.mul_add, Nat.mul_one, pow_add, pow_add]
  calc
    (2^(pack w a).length * 2^(bits w s).length)*b^2 ≤
        (2^(c+k) * 2^(bits w s).length)*b^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ = 2^c * 2^(bits w s).length * (2^k*b^2) := by rw [pow_add]; ring
    _ ≤ 2^c * 2^(bits w s).length * (2^45*d^2) :=
      Nat.mul_le_mul_left _ hpay
    _ = (2^c * 2^45) * (2^(bits w s).length*d^2) := by ring
    _ ≤ (2^c * 2^45) * (2^((c+45)*s.length)*M^2) :=
      Nat.mul_le_mul_left _ ih
    _ = (2^((c+45)*s.length) * (2^c * 2^45))*M^2 := by ring

theorem Chain.telescope (h : Chain w M s d) :
    0 < d ∧ 2^(bits w s).length*d^2 ≤
      2^((w+1+metaBits r L+45)*s.length)*M^2 := by
  induction h with
  | start hM => simpa [bits] using hM
  | @skip s d rem hs hr ih =>
    refine ⟨ih.1, telescope_step w M d d s ⟨rem, none⟩ 0 ?_ ?_ ih.2⟩
    · simpa using pack_length w (⟨rem, none⟩ : Frame r L)
    · simp
      exact Nat.le_mul_of_pos_left _ (by positivity)
  | @save s d rem b hs hr a hk hb hpay ih =>
    refine ⟨hb, telescope_step w M d b s ⟨rem, some a⟩ a.index.size ?_ hpay ih.2⟩
    simpa using pack_length w (⟨rem, some a⟩ : Frame r L)

theorem Chain.length (h : Chain w M s d) :
    (bits w s).length ≤ (w+1+metaBits r L+45)*s.length + 2*M.size := by
  obtain ⟨hd, ht⟩ := h.telescope
  have ha := Nat.lt_size_self M
  have hp : 0 < 2 ^ ((w+1+metaBits r L+45)*s.length) := by positivity
  have hd2 : 1 ≤ d^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hd))
  have hsq : M^2 < (2^M.size)^2 := Nat.pow_lt_pow_left ha (by decide)
  have hx : 2^(bits w s).length <
      2^((w+1+metaBits r L+45)*s.length + 2*M.size) := by
    calc
      2^(bits w s).length ≤ 2^(bits w s).length*d^2 := by
        simpa using Nat.mul_le_mul_left (2^(bits w s).length) hd2
      _ ≤ 2^((w+1+metaBits r L+45)*s.length)*M^2 := ht
      _ < 2^((w+1+metaBits r L+45)*s.length)*(2^M.size)^2 :=
        Nat.mul_lt_mul_of_pos_left hsq hp
      _ = 2^((w+1+metaBits r L+45)*s.length + 2*M.size) := by
        simp only [pow_add, ← pow_mul, Nat.mul_comm]
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp hx)

end PathPrinting.Forest.Frame
