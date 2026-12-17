module

public import PathPrinting.SlotWiring
public import PathPrinting.SwapQuery

@[expose] public section
namespace PathPrinting.Physical

/-- The numeric slot index, independently of its branch. -/
def slotNumber {p q : ℕ} : Loc p q → ℕ
  | .inl j => j.val
  | .inr j => j.val

theorem slotNumber_lt {p q : ℕ} (j : Loc p q) :
    slotNumber j < 2 ^ (p + q) := by
  cases j with
  | inl j =>
    exact lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  | inr j => exact j.isLt

/-- Vertex wires, then one branch wire, then little-endian slot wires. -/
def bus {V : Type} {u : ℕ} (e : V ↪ Word u) (p q : ℕ) :
    V × Loc p q ↪ Word (u + 1 + (p + q)) where
  toFun x := Fin.append (Fin.append (e x.1) (fun _ => auxiliary x.2))
    (fun i => (slotNumber x.2).testBit i.val)
  inj' := by
    intro x y h
    have hv : e x.1 = e y.1 := by
      funext i
      have hi := congrFun h (Fin.castAdd (p+q) (Fin.castAdd 1 i))
      simpa using hi
    have hb : auxiliary x.2 = auxiliary y.2 := by
      have hi := congrFun h (Fin.castAdd (p+q) (Fin.natAdd u (0 : Fin 1)))
      simpa using hi
    have hn : slotNumber x.2 = slotNumber y.2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < p + q
      · have ht := congrFun h (Fin.natAdd (u+1) ⟨i, hi⟩)
        change Fin.append (Fin.append (e x.1) (fun _ => auxiliary x.2))
          (fun k => (slotNumber x.2).testBit k.val) (Fin.natAdd (u+1) ⟨i, hi⟩) =
          Fin.append (Fin.append (e y.1) (fun _ => auxiliary y.2))
          (fun k => (slotNumber y.2).testBit k.val) (Fin.natAdd (u+1) ⟨i, hi⟩) at ht
        simpa only [Fin.append_right] using ht
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotNumber_lt x.2)
            (Nat.pow_le_pow_right (by omega) (by omega : p+q ≤ i))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotNumber_lt y.2)
            (Nat.pow_le_pow_right (by omega) (by omega : p+q ≤ i)))]
    apply Prod.ext (e.injective hv)
    cases hx : x.2 <;> cases hy : y.2 <;>
      simp_all [auxiliary, slotNumber, Fin.ext_iff]

theorem bus_vertex {V : Type} {u p q : ℕ} (e : V ↪ Word u)
    (v : V) (j : Loc p q) (i : Fin u) :
    bus e p q (v,j) (Fin.castAdd (p+q) (Fin.castAdd 1 i)) = e v i := by
  simp [bus]

theorem bus_branch {V : Type} {u p q : ℕ} (e : V ↪ Word u)
    (v : V) (j : Loc p q) :
    bus e p q (v,j) (Fin.castAdd (p+q) (Fin.natAdd u (0 : Fin 1))) =
      auxiliary j := by
  simp [bus]

theorem bus_digit {V : Type} {u p q : ℕ} (e : V ↪ Word u)
    (v : V) (j : Loc p q) (i : Fin (p+q)) :
    bus e p q (v,j) (Fin.natAdd (u+1) i) = (slotNumber j).testBit i.val := by
  simp [bus]

theorem bus_high {V : Type} {u p q : ℕ} (e : V ↪ Word u)
    (v : V) (j : Fin (2^p)) (i : Fin (p+q)) (hi : p ≤ i.val) :
    bus e p q (v, .inl j) (Fin.natAdd (u+1) i) = false := by
  rw [bus_digit]
  exact Nat.testBit_lt_two_pow
    (lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) hi))

end PathPrinting.Physical
