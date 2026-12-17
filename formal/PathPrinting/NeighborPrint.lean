module

public import PathPrinting.NeighborRun
public import PathPrinting.BallPadding

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Slots Paid Forest

variable {b A : ℕ} {α : ℝ}

/-- Public parameters are chosen before the graph and its slot bank.
The bill counts controlled powers and reservations for Grover access.
The conclusion controls errors of absence on the adaptive exploration
as well as the original clock and sample errors. -/
theorem ball_slots (V : Type) [Fintype V] [LinearOrder V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (M δ : ℝ) (hd : 0 < δ) :
    let N := Fintype.card V
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      P.heightCap N ≤ maxDepth A α N ∧ P.Planned b α N M (nodeBudget A α N (δ/2)) ∧
      ∀ (G : SimpleGraph V) (s t : V) (c : V → ℕ) (B : Bank V c) (K : ℕ),
        let r := P.repetitions b A α N δ
        let C := P.multiplier r b A α * P.coefficient b α N
        let law := P.slotLaw B r G b A α s t K M
        Bound law ⌈C * Real.sqrt ((K:ℝ)*M)⌉₊ ∧
        (CoversGraph B G → Capacity G c → OnePin.mass (cut G s (weight c)) ≤ M →
          G.dist s t ≤ K → (∃ p : G.Walk s t, Promise p b A α) →
          Meets law (Printed G s t)
            (C * Real.sqrt ((G.dist s t:ℝ)*OnePin.mass (cut G s (weight c)))) δ) := by
  intro N
  obtain ⟨P,h,hγ,hL,hcap,hrisk,hplan⟩ := plan_sized hb hA ha ha' N M (δ/2) (by positivity)
  refine ⟨P,h,hγ,depth_le hb hA ha ha' hγ N,hplan,?_⟩
  intro G s t c B K r C law
  constructor
  · have hh := P.slotBound B r G b A α s t K M
    rw [h.price_eq,← mul_assoc] at hh
    exact hh
  · rintro hB hc hm hk ⟨p,hp⟩
    have hn : (p.length:ℝ) ≤ N := by exact_mod_cast hp.length.2
    have hs := hp.slotDeadline h hc hB r hm (h.capped hm hp.length.2 hcap)
      (le_trans (by linarith : 4*(p.length:ℝ) ≤ 4*N) hL) hk
    dsimp only at hs
    rw [h.price_eq,← mul_assoc,hp.shortest] at hs
    apply hs.weaken (fun _ q => q) le_rfl
    rw [← hp.shortest]
    refine le_trans ?_ (Settings.overall (b := b) (A := A) (α := α) hd hrisk)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) (h.nodeRisk_nonneg r))
      (by positivity)

end PathPrinting.Balls
