module

public import PathPrinting.DispatchTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

open Scribe
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}
  {x : StreamState V a} {m k K M j n : ℕ} {z : Page V}

theorem Journey.bound {w l : ℕ} {o : Option (Tick V (StreamState V a))}
    (t : r.Journey x m o w l) (h : r.Realizes hr c) (hm : m < budgetRange V) :
    l ≤ w+2 ∧ w ≤ m := by
  obtain ⟨hl,hw⟩ := t.cost h hm
  cases he : streamDraw x <;> simp [he] at hl <;> omega

/-- Ticks include zero-price control transitions. Instruction counts
include table halts and seed draws. Writes are bounded separately. -/
theorem Realizes.account (h : r.Realizes hr c) {φ : StreamState V a → ℕ}
    (hφ : Amortized (streamStep hr a c) φ) (hm : m < budgetRange V)
    (run : History r.Journey k x m z j n) :
    z.2 ≤ m ∧ z.1.2.length ≤ j ∧ j ≤ k ∧ j ≤ 2*z.2 + φ x + 1 ∧ n ≤ z.2 + 2*j := by
  induction run with
  | empty => simp
  | abortStep t =>
    have := t.bound h hm
    simp only [List.length_nil]
    omega
  | stop t =>
    have := t.bound h hm
    simp only [List.length_nil]
    omega
  | @more k m w l j n x y v z t _ ih =>
    have hi := ih ((Nat.sub_le m w).trans_lt hm)
    have := t.bound h hm
    have hc := hφ _ _ _ _ (t.more h hm)
    have hv : v.toList.length ≤ 1 := by cases v <;> simp
    simp only [keep,List.length_append]
    omega

theorem Realizes.counts (h : r.Realizes hr c) (hm : m < budgetRange V)
    (run : History r.Journey k none m z j n) :
    z.2 ≤ m ∧ z.1.2.length ≤ j ∧
      j ≤ min k (2*z.2 + 4*attempts (Fintype.card V) (a+2)+2) ∧
      n ≤ 5*z.2 + 8*attempts (Fintype.card V) (a+2)+4 := by
  obtain ⟨φ,hφ,h₀⟩ := stream_credit hr a c
  have := h.account hφ hm run
  omega

end PathPrinting.Forest.Dispatch
