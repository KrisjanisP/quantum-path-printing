module

public import PathPrinting.OuterLimit
public import PathPrinting.OuterRays

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

def mass {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) (d : Fin n → ℕ) :=
  OnePin.mass (Slots.cut G s (weight d))

theorem mass_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) (d : Fin n → ℕ) :
    0 ≤ mass G s d := by
  unfold mass OnePin.mass
  exact Finset.sum_nonneg fun v _ => Slots.cut_nonneg G s _ (weight_nonneg d) v

variable {n w b k K : ℕ} {M : ℝ} {d : Fin n → ℕ}
    {G : SimpleGraph (Fin n)} {s t : Fin n}

/-- Every upper bound on the final cost is public. The successful
invoice can be smaller, since it uses the distance and component mass. -/
structure Sufficient (n w b : ℕ) : Prop where
  size : ∃ k, n ≤ 2^k ∧ w+1 ≤ 2^k ∧ 5*(k+1) ≤ b
  rules : Rules n w b (lamps n w b) (rangeCap w b) (equipment n w b)
  price : coefficient n w b (lamps n w b) (rangeCap w b) (equipment n w b) ≤ (base w b:ℝ)^1024

variable [NeZero n] {z : Menu n w b} {code : Writer n w b d G}

theorem Sufficient.success (h : Sufficient n w b)
    (hi : (z.engine (equipment n w b) d G).Installed code)
    (hc : Capacity G d) (hw : Bounded (core G s t) w) (hne : s ≠ t)
    (hr : G.Reachable s t) (hk : G.dist s t ≤ K)
    (hm : mass G s d ≤ M) (hu : M ≤ (2:ℝ)^b) :
    Meets (run code s t K M) (Forest.Printed G s t)
      (bill w b (G.dist s t) (mass G s d)) (1/(2:ℝ)^b) := by
  obtain ⟨p,_,hp⟩ := hr.exists_path_of_dist
  obtain ⟨f,hf⟩ := calibrated h.rules (rays n w b).1 hw hp hc (hm.trans hu)
  obtain ⟨k,hn,hrank,hb⟩ := h.size
  have hl (e : Tag b) : (z.engine (equipment n w b) d G).limit e ≤ slice b :=
    (Nat.le_succ _).trans (lim_le h.rules.pins h.rules.rank e)
  have he := (settings_ok n w b (1024*bits b)).2.2.2.2.2
  have hs := z.prints h.rules hf hw hne (M := mass G s d) le_rfl hl hn hrank (by omega) he
  have hbill : bill w b (G.dist s t) (mass G s d) ≤ bill w b K M :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr hk)
      hm (mass_nonneg ..) (by positivity))) (by positivity)
  exact hi.meets (hs.weaken (fun _ x => x) (mul_le_mul_of_nonneg_right h.price
    (Real.sqrt_nonneg _)) le_rfl) (hbill.trans (Nat.le_ceil _))

end PathPrinting.Blocks.Outer
