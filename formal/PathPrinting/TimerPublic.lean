module

public import PathPrinting.TimerBill

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten Spool

/-- The writer stack and fuel at the tick boundary, and both buffers
used by the timer, including its nonlive side and the bank selector. -/
abbrev SerialBanks (V I : Type) (R : Rules) (g n : ℕ) :=
  let d := 2*(driver R g n).depth
  (Spool.Store V I d × Fin (Script.fuel d+2)) × Scratch R n

def serialBits (R : Rules) (n : ℕ) := outerBits R n + (1+2*startup R n)

variable {R : Rules} {g n : ℕ} {β α : ℝ}

private theorem product_space {V I : Type} [Fintype V] [Fintype I] {d m k b w : ℕ}
    (hb : Fintype.card (Banks V I d m) ≤ 2^k) :
    Fintype.card ((Spool.Store V I d × Fin (Script.fuel d+2)) × Timer.Chip.Memory b w) ≤
      2^(k+(1+2*Timer.Chip.lineSize b w)) := by
  have ho : Fintype.card (Spool.Store V I d × Fin (Script.fuel d+2)) ≤ 2^k := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))).trans hb
  rw [Fintype.card_prod,Timer.Chip.memory_card,pow_add _ k]
  exact Nat.mul_le_mul_right _ ho

theorem Ten.Public.serial_space (h : Public R g n β α)
    {V I : Type} [Fintype V] [Fintype I] (hn : Fintype.card V = n)
    (hi : Fintype.card I ≤ 2^size n) :
    Fintype.card (SerialBanks V I R g n) ≤ 2^serialBits R n := by
  exact product_space (b := chipDepth R n) (w := chipWidth n)
    (h.banks hn hi (Nat.zero_le n) (M := 0) (by positivity))

/-- The charge on this law is the sum of serial timer writes, scheduled
walk powers, fair bits and verifier fetches. Preclipping and controller operations
are outside this sum. -/
def SerialRuns (h : Public R g n β α) (q : Circuits R n) :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℕ) (s t : V) (S : Socket G I) (a : Fetch V I), Fintype.card V = n →
    (Fintype.card I ≤ 2^size n → Fintype.card (SerialBanks V I R g n) ≤ 2^serialBits R n) ∧
    ∀ K M, K ≤ n → M ≤ 2*(n:ℝ)^2 → ∀ x : Scratch R n,
      let p := serial q S c h s t a K M x
      Bound p (serialCap R n (ceiling n K M)) ∧
        ∀ w : G.Walk s t, w.IsPath → DeletionCount w β → Capacity G c →
          let W := OnePin.mass (cut G s (weight c))
          W ≤ M → G.dist s t ≤ K → Numbering G a S.slot →
          w.length = G.dist s t ∧ Meets p (Forest.Printed G s t)
            (serialPrice R n (successPrice n (G.dist s t) W)) ((n:ℝ)^(-α))

theorem Ten.Public.serial_runs (h : Public R g n β α) (q : Circuits R n) :
    SerialRuns h q := by
  intro V I _ _ _ G c s t S a hn
  refine ⟨h.serial_space hn,?_⟩
  intro K M hk hm x
  refine ⟨serial_hard q S c h s t a hk hm x,?_⟩
  intro w hp hd hcap W hw hK ha
  obtain ⟨he,hs⟩ := (h.shared G c s t S a hn K M).2.2 w hp hd hcap hw hm hK ha
  exact ⟨he,serial_success q S c h s t a hk hm x hs⟩

/-- The three clock programs are chosen before the graph, ports, budget,
input bits or responses. A single boot covers the entire printer. -/
theorem electrical_serial (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, ∃ h : Public R g n β α,
      SerialRuns h (circuits R n) := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).serial_runs _⟩⟩

end PathPrinting.Electrical
