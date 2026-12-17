module

public import PathPrinting.ArborRowPad

@[expose] public section
namespace PathPrinting.Bits.Schedule

variable {w : ℕ}

/-- Index a padded block in layer, word, bit order without assembling its code. -/
def dispatch (p : Schedule w) (t : ℕ) (src : Bool) (k : ℕ) : Option (Write 6 w) :=
  if hk : k < t * 6 * w then
    have hw : 0 < w := Nat.pos_of_ne_zero (fun e => by subst w; exact Nat.not_lt_zero k hk)
    let i : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
    let j : Fin 6 := ⟨k / w % 6, Nat.mod_lt _ (by decide)⟩
    let layer := k / w / 6
    some ⟨parity src layer, (j, i), p.paddedLine layer (j, i)⟩
  else none

private theorem pad_get (p : Schedule w) {t i : ℕ} (hi : i < t) :
    (p.program.pad t)[i]? = some (p.paddedLine i) := by
  rw [Program.pad]
  by_cases hp : i < p.len
  · have hlen : i < p.program.length := by rwa [p.length]
    rw [List.getElem?_append_left hlen]
    simp only [program, List.getElem?_map, List.getElem?_range hp, Option.map_some,
      paddedLine, ite_eq_left hp]
  · have hlen : p.program.length ≤ i := p.length.trans_le (Nat.le_of_not_gt hp)
    rw [List.getElem?_append_right hlen, p.length, List.getElem?_replicate]
    have hpad : i - p.len < t - p.len := by omega
    simp only [ite_eq_left hpad, paddedLine, ite_eq_right hp]

theorem dispatch_eq (p : Schedule w) {t : ℕ} (ht : p.len ≤ t) (src : Bool) (k : ℕ) :
    p.dispatch t src k = ((p.block t).code src)[k]? := by
  by_cases hk : k < t * 6 * w
  · rw [dispatch, dite_eq_left hk]
    have hw : 0 < w := Nat.pos_of_ne_zero (fun e => by subst w; exact Nat.not_lt_zero k hk)
    let i : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
    let j : Fin 6 := ⟨k / w % 6, Nat.mod_lt _ (by decide)⟩
    let layer := k / w / 6
    have hword : k / w < t * 6 := (Nat.div_lt_iff_lt_mul hw).2 hk
    have hlayer : layer < t := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).2 hword
    have hsplit : layer * 6 + j.val = k / w := by
      simpa only [layer, j, Nat.mul_comm] using Nat.div_add_mod (k / w) 6
    have hindex : layer * (6 * w) + (j.val * w + i.val) = k := by
      calc
        _ = (layer * 6 + j.val) * w + i.val := by
          simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        _ = k := by
          rw [hsplit]
          simpa only [i, Nat.mul_comm] using Nat.div_add_mod k w
    have h := Program.assemble_get (p.program.pad t) src layer (p.paddedLine layer)
      (pad_get p hlayer) j i
    rw [hindex] at h
    exact h.symm
  · rw [dispatch, dite_eq_right hk]
    exact (List.getElem?_eq_none ((p.block_len ht src).trans_le (Nat.le_of_not_gt hk))).symm

end PathPrinting.Bits.Schedule
