module

public import PathPrinting.OuterPublic
public import PathPrinting.PrintAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Electrical SimpleGraph Balls Paid Forest

variable {n w b k K D : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {s t : Fin n}
    {z : Menu n w b}

omit [NeZero n] in
theorem uniform_room (hn : n ≤ 2^k) (hb : 5*(k+1) ≤ b) (hd : D ≤ n) :
    2*(D:ℝ)*n ≤ (2:ℝ)^b := by
  have hl := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hd.trans hn)) hn
  rw [← pow_succ',← pow_add] at hl
  exact_mod_cast hl.trans (Nat.pow_le_pow_right (by decide) (by omega : k+1+k ≤ b))

/-- The upper capacity is a bound on the number of incident
edges. Every filter uses the same doubled capacities. -/
theorem Service.uniform {code : Writer n w b (fun _ => 2*D) G}
    (h : Service z code) (hn : n ≤ 2^k) (hb : 5*(k+1) ≤ b) (hd : 1 ≤ D) (hu : D ≤ n)
    (hc : ∀ v, ports G v ≤ D) (hw : Bounded (core G s t) w)
    (hne : s ≠ t) (hr : G.Reachable s t) (hk : G.dist s t ≤ K) :
    Meets (run code s t K (2*(D:ℝ)*n)) (Forest.Printed G s t)
      (bill w b (G.dist s t) (2*(D:ℝ)*n)) (1/(2:ℝ)^b) := by
  have hm : mass G s (fun _ => 2*D) ≤ 2*(D:ℝ)*n := by
    simpa only [mass,Fintype.card_fin] using uniform_mass G s D
  have cap : Capacity G (fun _ => 2*D) :=
    ⟨fun _ => by omega,fun v => (hc v).trans (by omega)⟩
  exact (h.delivers s t K _ cap hw hne hr hk hm (uniform_room hn hb hu)).weaken
    (fun _ x => x) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))) (by positivity)) le_rfl

theorem Service.matrix {code : Writer n w b (fun _ => 2*n) G}
    (h : Service z code) (hn : n ≤ 2^k) (hb : 5*(k+1) ≤ b)
    (hw : Bounded (core G s t) w) (hne : s ≠ t) (hr : G.Reachable s t) (hk : G.dist s t ≤ K) :
    Meets (run code s t K (2*(n:ℝ)*n)) (Forest.Printed G s t)
      ((base w b:ℝ)^1024*(n*Real.sqrt (2*(G.dist s t:ℝ)))) (1/(2:ℝ)^b) := by
  have he : bill w b (G.dist s t) (2*(n:ℝ)*n) =
      (base w b:ℝ)^1024*(n*Real.sqrt (2*(G.dist s t:ℝ))) := by
    rw [bill,show (G.dist s t:ℝ)*(2*n*n) = (n:ℝ)^2*(2*G.dist s t) by ring,
      Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [← he]
  exact h.uniform hn hb (NeZero.pos n) le_rfl (fun v => by simpa using ports_le G v) hw hne hr hk

end PathPrinting.Blocks.Outer
