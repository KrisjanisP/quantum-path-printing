module

public import PathPrinting.TriadAccess

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin

def total {l : ℕ} (f : Fin l → Bool) : (m : ℕ) → m ≤ l → ℕ
  | 0, _ => 0
  | m+1, h => total f m (by omega) + (f ⟨m,h⟩).toNat

theorem total_le {l : ℕ} (f : Fin l → Bool) (m : ℕ) (hm : m ≤ l) :
    total f m hm ≤ m := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have hb : (f ⟨m,hm⟩).toNat ≤ 1 := by cases f ⟨m,hm⟩ <;> decide
    rw [total]
    exact Nat.add_le_add (ih (by omega)) hb

private theorem total_eq_zero {l : ℕ} (f : Fin l → Bool) (m : ℕ) (hm : m ≤ l) :
    total f m hm = 0 ↔ ∀ j : Fin l, j.val < m → f j = false := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have hb : (f ⟨m,hm⟩).toNat = 0 ↔ f ⟨m,hm⟩ = false := by
      cases f ⟨m,hm⟩ <;> decide
    rw [total,Nat.add_eq_zero_iff,ih,hb]
    constructor
    · rintro ⟨h,hLast⟩ j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact h j hj'
      · have he : j = ⟨m,hm⟩ := Fin.ext hj'
        exact he.symm ▸ hLast
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h ⟨m,hm⟩ (Nat.lt_succ_self m)⟩

theorem total_ne {l : ℕ} {Ω I : Type} (b : Ω → I → Bool) (z : Fin l → Ω) (i : I)
    (m : ℕ) (hm : m ≤ l) :
    total (fun j => b (z j) i) m hm ≠ 0 ↔ birth b z i < m := by
  simpa only [not_le] using
    not_congr ((total_eq_zero (fun j => b (z j) i) m hm).trans (birth_ge b z i m hm).symm)

theorem total_bits {l h : ℕ} {Ω I : Type} (b : Ω → I → Bool) (z : Fin l → Ω) (i : I)
    (m : ℕ) (hm : m ≤ l) (hl : l < 2^h) :
    (BitVec.ofNat h (total (fun j => b (z j) i) m hm)).toFin ≠ 0 ↔ birth b z i < m := by
  let t := total (fun j => b (z j) i) m hm
  have hv : (BitVec.ofNat h t).toFin.val = t := by
    change (BitVec.ofNat h t).toNat = t
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (((total_le _ m hm).trans hm).trans_lt hl)]
  have hz : (BitVec.ofNat h t).toFin = 0 ↔ t = 0 := by
    constructor
    · intro he
      rw [← hv, he]
      rfl
    · intro he
      exact Fin.ext (hv.trans he)
  exact (not_congr hz).trans (total_ne b z i m hm)

end PathPrinting.Blocks.Triad
