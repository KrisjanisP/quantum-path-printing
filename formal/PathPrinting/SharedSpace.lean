module

public import PathPrinting.SharedAccess
public import PathPrinting.SharedCost

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Paid Ten Spool Balls Slots

/-- Include the outer banks, the active timer file, a stack pointer
and a clipped operand. The event counter is an external observation. -/
abbrev Spool.Clocked (V I : Type) (d m : ℕ) :=
  Banks V I d m × Timer.Store m d × Fin (d+1) × Fin (m+2)

def clockedBits (R : Rules) (n : ℕ) :=
  outerBits R n + (2490*size n+1 + frameFactor R*size n*(830*size n+3))

variable {V I : Type} [Fintype V] [Fintype I] {R : Rules} {g n K : ℕ} {β α M : ℝ}

theorem Ten.Public.clocked (h : Public R g n β α) (hn : Fintype.card V = n)
    (hi : Fintype.card I ≤ 2^size n) (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) :
    Fintype.card (Clocked V I (2*(driver R g n).depth) (timer R g n K M)) ≤
      2^clockedBits R n := by
  let d := 2*(driver R g n).depth
  let m := timer R g n K M
  let w := 830*size n
  have ht : m < 2^w := h.timer_bound hk hm
  have hf : m+2 ≤ 2^(w+1) := by rw [pow_succ]; omega
  have hd : d+1 ≤ 2^d := Nat.lt_two_pow_self
  change Fintype.card (Banks V I d m × Timer.Store m d × Fin (d+1) × Fin (m+2)) ≤ _
  conv_lhs =>
    rw [Fintype.card_prod]
    rhs
    rw [Fintype.card_prod]
    rhs
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul (h.banks hn hi hk hm)
    (Nat.mul_le_mul (Timer.store_card (d := d) ht) (Nat.mul_le_mul hd hf))).trans
  rw [← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have he : d ≤ frameFactor R*size n := h.frame_depth
  unfold clockedBits w
  nlinarith [Nat.mul_le_mul_right (830*size n+3) he]

/-- The same banked execution has both a hard cap and a joint success
price after replacing the invoice by the three observed counts. -/
theorem Ten.Public.counted_run (h : Public R g n β α) [DecidableEq V]
    {G : SimpleGraph V} (S : Socket G I) (c : V → ℕ) (s t : V) (a : Fetch V I)
    (hn : Fintype.card V = n) (K : ℕ) (M : ℝ) (u : ℕ) :
    let p := Spool.counted u (journal S c h s t a K M)
    Bound p (u+(1+4*u)*ceiling n K M) ∧
      ∀ w : G.Walk s t, w.IsPath → DeletionCount w β → Capacity G c →
        let W := OnePin.mass (cut G s (weight c))
        W ≤ M → M ≤ 2*(n:ℝ)^2 → G.dist s t ≤ K → Numbering G a S.slot →
        w.length = G.dist s t ∧ Meets p (Forest.Printed G s t)
          (u+(1+4*(u:ℝ))*successPrice n (G.dist s t) W) ((n:ℝ)^(-α)) := by
  obtain ⟨hc,_,hs⟩ := h.shared G c s t S a hn K M
  refine ⟨hc.hard u,?_⟩
  intro w hp hd hcap W hw hm hk ha
  obtain ⟨he,hz⟩ := hs w hp hd hcap hw hm hk ha
  exact ⟨he,hc.reprice u hz⟩

end PathPrinting.Electrical
