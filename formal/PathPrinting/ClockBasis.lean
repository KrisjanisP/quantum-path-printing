module

public import PathPrinting.ReadingBasis
public import PathPrinting.ClockModel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a : ℕ} {c : V → ℕ} {T : Option ℕ}

theorem storedScale_le (e : ScaleKey V a) (b : Store V a) :
    (storedScale e b).getD 0 ≤ 8*Fintype.card V := by
  by_cases hb : ∃ x, e x = b
  · obtain ⟨⟨K,x⟩,rfl⟩ := hb
    rw [storedScale_at]
    rcases x.1 with _ | ⟨i,_⟩
    · exact Nat.zero_le _
    · exact Nat.le_of_lt_succ i.isLt
  · simp [storedScale,Flat.transfer,Function.extend,hb]

def ClockCommand.Measured (d : ℕ) : ClockCommand p a c T S → Prop
  | .read (μ := μ) (w := w) z _ => z.readout.OnBits z.clock d μ w
  | _ => True

theorem ClockCommand.measured (q : ClockCommand p a c T S)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) :
    q.Measured (92*Nat.clog 2 (Fintype.card V)) := by
  cases q with
  | read z => exact (z.basis ht ha hc).2
  | _ => trivial

theorem ClockProgram.measured (P : ClockProgram p a c)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (b : Store V a) : (P.code b).Measured (92*Nat.clog 2 (Fintype.card V)) :=
  (P.code b).measured (storedScale_le P.key b) ha hc

end PathPrinting.Forest
