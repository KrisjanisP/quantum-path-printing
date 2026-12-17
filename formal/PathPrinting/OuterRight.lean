module

public import PathPrinting.OuterLength

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open SimpleGraph Electrical Balls Paid Forest Thin.Grid

variable {n w D b : ℕ} [NeZero n] {a : ℝ} {G : SimpleGraph (Fin n)}

/-- Constant-capacity specialization in the Shot ledger. M bounds
the whole graph. The success price uses the actual distance. -/
def PricedAt (b w : ℕ) (a : ℝ) (G : SimpleGraph (Fin n)) (D : ℕ)
    (z : Menu n (clipRank n w) b)
    (code : Writer n (clipRank n w) b (fun _ => 2*D) G) :=
  let r := clipRank n w
  let M := 2*(D:ℝ)*n
  Service z code ∧
    (∀ K ≤ n, Finite (Saved z (fun _ => 2*D) G K M) ∧
      Nat.card (Saved z (fun _ => 2*D) G K M) ≤ 2^(2500*(w+1)*bits b^2)) ∧
    ∀ s t K, Bound (run code s t K M) (deadline r b K M) ∧
      ((∀ v, ports G v ≤ D) → Bounded (core G s t) w → s ≠ t → G.Reachable s t →
        G.dist s t ≤ K → Meets (run code s t K M) (Forest.Printed G s t)
          (bill r b (G.dist s t) M) ((n:ℝ)^(-a)))

theorem priced_at {z : Menu n (clipRank n w) b}
    {code : Writer n (clipRank n w) b (fun _ => 2*D) G}
    (h : Service z code) (hd : 1 ≤ D) (hu : D ≤ n) (hl : confidence n a ≤ b) :
    PricedAt b w a G D z code := by
  obtain ⟨hn,_⟩ := labels_le n w
  have hb := (confidence_le n a).trans hl
  refine ⟨h,?_,?_⟩
  · intro K hk
    obtain ⟨hf,hS⟩ := h.space K _ hk (uniform_room hn hb hu)
    refine ⟨hf,hS.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (min_le_left _ _) 1))
  · intro s t K
    refine ⟨h.hard s t K _,?_⟩
    intro hc hw he hr hk
    exact (h.uniform hn hb hd hu hc (clipped hw) he hr hk).weaken
      (fun _ hz => hz) le_rfl ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)).trans (confidence_error a))

def Priced (w : ℕ) (a : ℝ) (G : SimpleGraph (Fin n)) (D : ℕ) :=
  PricedAt (confidence n a) w a G D

theorem priced {z : Menu n (clipRank n w) (confidence n a)}
    {code : Writer n (clipRank n w) (confidence n a) (fun _ => 2*D) G}
    (h : Service z code) (hd : 1 ≤ D) (hu : D ≤ n) : Priced w a G D z code :=
  priced_at h hd hu le_rfl

/-- Choose public stations once for any requested confidence exponent.
The per-graph recipes cost at most X^1024 sqrt(2 D n d) on success.
Here D = n covers every graph; bounded D gives the list scale. -/
theorem block_printer (n : ℕ) [NeZero n] (w : ℕ) (a : ℝ) :
    ∃ z : Menu n (clipRank n w) (confidence n a),
      ∀ (G : SimpleGraph (Fin n)) (D : ℕ), 1 ≤ D → D ≤ n →
        ∃ code : Writer n (clipRank n w) (confidence n a) (fun _ => 2*D) G,
          Priced w a G D z code := by
  obtain ⟨hn,hw⟩ := labels_le n w
  obtain ⟨z,hz⟩ := grid_printer hn hw (confidence_le n a)
  refine ⟨z,?_⟩
  intro G D hd hu
  obtain ⟨code,h⟩ := hz G (fun _ => 2*D)
  exact ⟨code,priced h hd hu⟩

end PathPrinting.Blocks.Outer
