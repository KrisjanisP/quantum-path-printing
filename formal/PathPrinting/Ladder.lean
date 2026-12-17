module

public import PathPrinting.Fresh

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

def scanScale (b : ℕ) (e : Fin (b+1) → ℝ) (j : ℕ) : ℕ → Fin (b+1)
  | 0 => Fin.last b
  | r+1 => if hj : j ≤ b then
      if 1/2 ≤ e ⟨j,Nat.lt_succ_of_le hj⟩ then ⟨j,Nat.lt_succ_of_le hj⟩
      else scanScale b e (j+1) r
    else Fin.last b

theorem scanScale_eq {b : ℕ} (e : Fin (b+1) → ℝ) :
    scanScale b e 0 (b+1) = crossing e := by
  classical
  have aux : ∀ r j, j+r = b+1 →
      (∀ k : Fin (b+1), k.val < j → e k < 1/2) →
      scanScale b e j r = crossing e := by
    intro r
    induction r with
    | zero =>
      intro j hj hprev
      have hn : ¬∃ n : ℕ, ∃ hn : n ≤ b, 1/2 ≤ e ⟨n,Nat.lt_succ_of_le hn⟩ := by
        rintro ⟨n,hn,he⟩
        have hh := hprev ⟨n,Nat.lt_succ_of_le hn⟩ (by omega)
        linarith
      rw [scanScale, crossing, dite_eq_right hn]
      rfl
    | succ r ih =>
      intro j hj hprev
      have hjb : j ≤ b := by omega
      rw [scanScale, dite_eq_left hjb]
      by_cases he : 1/2 ≤ e ⟨j,Nat.lt_succ_of_le hjb⟩
      · rw [ite_eq_left he]
        have hex : ∃ n : ℕ, ∃ hn : n ≤ b, 1/2 ≤ e ⟨n,Nat.lt_succ_of_le hn⟩ :=
          ⟨j,hjb,he⟩
        have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hjb,he⟩
        have hge : j ≤ Nat.find hex := by
          by_contra hn
          obtain ⟨hb,hacc⟩ := Nat.find_spec hex
          have hh := hprev ⟨Nat.find hex,Nat.lt_succ_of_le hb⟩ (by
            change Nat.find hex < j
            omega)
          linarith
        unfold crossing
        rw [dite_eq_left hex]
        apply Fin.ext
        change j = Nat.find hex
        omega
      · rw [ite_eq_right he]
        apply ih (j+1) (by omega)
        intro t ht
        by_cases htj : t.val < j
        · exact hprev t htj
        · have hv : t.val = j := by omega
          have ht' : t = ⟨j,Nat.lt_succ_of_le hjb⟩ := Fin.ext hv
          rw [ht']
          exact lt_of_not_ge he
  exact aux (b+1) 0 (by omega) (by intro k hk; omega)

end PathPrinting.Forest.Search
