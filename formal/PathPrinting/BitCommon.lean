module

public import PathPrinting.BitReuse
public import PathPrinting.BitTable

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open scoped GraphFlow
variable {V S : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u : ℕ} {c : V → ℕ} {T : Option ℕ}

abbrev Scratch (u : ℕ) := Bits.Duo 7 (67*u)

theorem scratch_card (u : ℕ) : Fintype.card (Scratch u) = 2^(938*u) := by
  rw [Bits.duo_card,show 2*(7*(67*u)) = 938*u by omega]

namespace ClockCommand

/-- Every read can start in arbitrary data left by its predecessor.
The charged writes are to the common scratch, including initialization. -/
def SharedTape (u n : ℕ) :
    (q : ClockCommand p a c T S) → q.Engine → q.Encoding n → Prop
  | .read (μ := μ) (w := w) z _, d, e =>
    let L := z.readout
    ∃ h : Bits.width z.wordBits ≤ 67*u,
      (d.writes h).length = d.cost ∧ d.cost ≤ bitRate u ∧
      ∀ m : Scratch u,
        Measures (d.wideUnitary h L.walk L.walk_norm m e) (L.ket z.clock e)
          (padRead e (L.read z.clock) L.null) μ ∧ w = 2^z.stages-1
  | _, _, _ => True

theorem Priced.shared {q : ClockCommand p a c T S} {d : q.Engine}
    (h : q.Priced u d) {n : ℕ} (e : q.Encoding n) :
    q.SharedTape u n d e := by
  cases q with
  | read z =>
    change z.Engine at d
    change z.readout.Basis z.clock ↪ (Fin n → Bool) at e
    change z.Priced u d at h
    have hw := h.fits
    refine ⟨hw,d.writes_length hw,h.2.2,?_⟩
    intro m
    rw [d.wideUnitary_eq hw z.readout.walk z.readout.walk_norm m e]
    exact h.measure _ e
  | _ => trivial

end ClockCommand

theorem ClockProgram.Priced.shared {P : ClockProgram p a c} {D : P.Engines}
    (h : P.Priced D) {n : ℕ} (E : P.Codes n) (x : Store V a) :
    (P.code x).SharedTape (Nat.clog 2 (Fintype.card V)) n (D x) (E x) :=
  (h x).shared (E x)

end PathPrinting.Forest
