module

public import PathPrinting.RailPoint

@[expose] public section

namespace PathPrinting.Hidden.Braid
open Parity Rail

/-- An involutive heap automorphism interchanging the distinguished
leaf and a prescribed leaf in the opposite half. -/
structure Shuffle {r : ℕ} (hr : 0 < r) (j : Fin r) where
  node : Equiv.Perm (Fin (4*r))
  row : Equiv.Perm (Row r)
  node_twice : Function.Involutive node
  row_twice : Function.Involutive row
  fixed : (node ⟨1,by omega⟩).val = 1
  select : row (false,⟨0,hr⟩) = (true,j)
  leaves : ∀ w, node (leaf w) = leaf (row w)
  fork : ∀ u v : Fin (4*r), 2 ≤ v.val → v.val/2 = u.val →
    2 ≤ (node v).val ∧ (node v).val/2 = (node u).val

private def flip (h m i : ℕ) : ℕ :=
  i ^^^ (m >>> (h - i.log2))

private theorem mask_lt {h m t : ℕ} (hm : m < 2 ^ h) (ht : t ≤ h) :
    m >>> (h - t) < 2 ^ t := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, Nat.add_sub_of_le ht]
  exact hm

/-- Below the top bit, XOR may change bits without changing the layer. -/
private theorem flip_layer {h m i : ℕ} (hm : m < 2 ^ h) (hi : i ≠ 0)
    (ht : i.log2 ≤ h) :
    2 ^ i.log2 ≤ flip h m i ∧ flip h m i < 2 ^ (i.log2 + 1) := by
  have hb := mask_lt hm ht
  have hp := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ i.log2)
  refine ⟨Nat.ge_two_pow_of_testBit ?_, Nat.xor_lt_two_pow Nat.lt_log2_self (hb.trans_le hp)⟩
  simp [flip, Nat.testBit_log2 hi, Nat.testBit_lt_two_pow hb]

private theorem flip_parent {h m i : ℕ} (hi : 2 ≤ i) (ht : i.log2 ≤ h) :
    flip h m i / 2 = flip h m (i / 2) := by
  have hlog : i.log2 = (i / 2).log2 + 1 := by simp only [Nat.log2_def i, hi, ite_true]
  have hsub : h - (i / 2).log2 = h - i.log2 + 1 := by omega
  unfold flip
  rw [Nat.xor_div_two, hsub, Nat.shiftRight_succ]

private theorem flip_base {h m : ℕ} (hm : m < 2 ^ h) :
    flip h m (2 ^ h) = 2 ^ h + m := by
  simp only [flip, Nat.log2_two_pow, Nat.sub_self, Nat.shiftRight_zero]
  have hp := Nat.two_pow_pos h
  have he := Nat.div_add_mod ((2 ^ h) ^^^ m) (2 ^ h)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at he
  simpa [Nat.div_self hp, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm] using he.symm

private def unleaf {r : ℕ} (i : Fin (4*r)) (hi : 2*r ≤ i.val) : Row r :=
  if h : i.val < 3*r then (false,⟨i.val - 2*r,by omega⟩)
  else (true,⟨i.val - 3*r,by omega⟩)

private theorem leaf_unleaf {r : ℕ} (i : Fin (4*r)) (hi : 2*r ≤ i.val) :
    leaf (unleaf i hi) = i := by
  apply Fin.ext
  unfold unleaf
  split <;> simp [leaf] <;> omega

theorem shuffle_exists {r h : ℕ} (hr : 0 < r) (hh : 2*r = 2^h) (j : Fin r) :
    Nonempty (Shuffle hr j) := by
  let m := r + j.val
  have hm : m < 2 ^ h := by
    rw [← hh]
    dsimp [m]
    omega
  have hsize : 4*r = 2 ^ (h + 1) := by rw [Nat.pow_succ, ← hh]; omega
  have hdepth (i : Fin (4*r)) (hi : i.val ≠ 0) : i.val.log2 ≤ h := by
    have hb : i.val < 2 ^ (h + 1) := hsize ▸ i.isLt
    have := (Nat.log2_lt hi).2 hb
    omega
  have hf_zero : flip h m 0 = 0 := by
    simp [flip, Nat.shiftRight_eq_zero _ _ hm]
  have hf_log (i : Fin (4*r)) : (flip h m i.val).log2 = i.val.log2 := by
    by_cases hi : i.val = 0
    · rw [hi, hf_zero]
    have hb := flip_layer hm hi (hdepth i hi)
    have hp := Nat.two_pow_pos i.val.log2
    exact (Nat.log2_eq_iff (by omega)).2 hb
  let f (i : Fin (4*r)) : Fin (4*r) := ⟨flip h m i.val, by
    by_cases hi : i.val = 0
    · rw [hi, hf_zero]; omega
    calc
      flip h m i.val < 2 ^ (i.val.log2 + 1) := (flip_layer hm hi (hdepth i hi)).2
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_succ (hdepth i hi))
      _ = 4*r := hsize.symm⟩
  have hf : Function.Involutive f := by
    intro i
    apply Fin.ext
    change (flip h m i.val ^^^ (m >>> (h - (flip h m i.val).log2))) = i.val
    rw [hf_log i]
    simp [flip, Nat.xor_assoc]
  have hf_leaf (w : Row r) : 2*r ≤ (f (leaf w)).val := by
    have hlo := leaf_range w
    have hhi := (leaf w).isLt
    have hi : (leaf w).val ≠ 0 := by omega
    have hl : (leaf w).val.log2 = h :=
      (Nat.log2_eq_iff hi).2 ⟨hh ▸ hlo, hsize ▸ hhi⟩
    change 2*r ≤ flip h m (leaf w).val
    calc
      2*r = 2 ^ (leaf w).val.log2 := hh.trans (congrArg (fun t : ℕ => 2 ^ t) hl.symm)
      _ ≤ flip h m (leaf w).val := (flip_layer hm hi (hdepth (leaf w) hi)).1
  let g (w : Row r) : Row r := unleaf (f (leaf w)) (hf_leaf w)
  have hleaves (w : Row r) : f (leaf w) = leaf (g w) :=
    (leaf_unleaf _ _).symm
  have hg : Function.Involutive g := by
    intro w
    apply leaf_inj
    rw [← hleaves, ← hleaves, hf]
  refine ⟨⟨hf.toPerm f, hg.toPerm g, hf, hg, ?_, ?_, hleaves, ?_⟩⟩
  · change flip h m 1 = 1
    have h1 : (1 : ℕ).log2 = 0 := by decide
    simp [flip, h1, Nat.shiftRight_eq_zero _ _ hm]
  · change g (false,⟨0,hr⟩) = (true,j)
    apply leaf_inj
    rw [← hleaves]
    apply Fin.ext
    change flip h m (2*r + 0 + 0) = 2*r + r + j.val
    simpa [hh, m, Nat.add_assoc] using flip_base hm
  · intro u v hv huv
    change 2 ≤ flip h m v.val ∧ flip h m v.val / 2 = flip h m u.val
    have hi : v.val ≠ 0 := by omega
    have ht := hdepth v hi
    have hp : 1 ≤ v.val.log2 := (Nat.le_log2 hi).2 (by simpa using hv)
    exact ⟨(Nat.pow_le_pow_right Nat.zero_lt_two hp).trans (flip_layer hm hi ht).1,
      (flip_parent hv ht).trans (congrArg (flip h m) huv)⟩

end PathPrinting.Hidden.Braid
