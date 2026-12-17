module

public import PathPrinting.ArborTurns
public import PathPrinting.ArborSeeds

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Physical

/-- Script counts, extra counts, seed draws, and ticks. -/
abbrev Book := Reader.Counts × Reader.Counts × ℕ × ℕ

def Book.total (Q : Tariff) (n a writes : ℕ) (z : Book) :=
  Q.basic*z.2.1.1 + Q.query*z.1.1 + Q.localOp*(z.1.2+z.2.1.2) +
    pairWidth n a*z.2.2.1 + writes + z.2.2.2

structure Book.Fits (n a l w writes : ℕ) (z : Book) : Prop where
  scripts : z.1 ≤ w • rates l
  other : z.2.1 ≤ w • basic (Nat.clog 2 n)
  seeds : z.2.2.1 ≤ attempts n (a+2)
  outputs : writes ≤ z.2.2.2
  ticks : z.2.2.2 ≤ 4*attempts n (a+2)+2*w+2

def overhead (n a : ℕ) := (pairWidth n a+8)*attempts n (a+2)+4

private theorem Book.Fits.script_counts {n a l w writes : ℕ} {z : Book}
    (h : Book.Fits n a l w writes z) :
    z.1.1 ≤ w*(6*(l+1)) ∧ z.1.2 ≤ w*(12*(l+1)+4) := by
  have hs := h.scripts
  simp only [Prod.le_def,Prod.smul_fst,Prod.smul_snd] at hs
  simpa only [rates,nsmul_eq_mul,Nat.cast_id] using hs

theorem Book.Fits.bound {n a l w writes : ℕ} {z : Book}
    (h : Book.Fits n a l w writes z) (Q : Tariff) :
    Book.total Q n a writes z ≤ (Q.rate (Nat.clog 2 n) l+4)*w+overhead n a := by
  have hs := h.script_counts
  have hb : z.2.1.1 ≤ w*(2*wireRate (Nat.clog 2 n)+136*Nat.clog 2 n) ∧
      z.2.1.2 ≤ w*6 := by
    have hb := h.other
    simp only [Prod.le_def,Prod.smul_fst,Prod.smul_snd] at hb
    simpa only [basic,nsmul_eq_mul,Nat.cast_id] using hb
  have hcost := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left Q.basic hb.1) (Nat.mul_le_mul_left Q.query hs.1))
    (Nat.mul_le_mul_left Q.localOp (Nat.add_le_add hs.2 hb.2))
  calc
    Book.total Q n a writes z ≤
        Q.basic*(w*(2*wireRate (Nat.clog 2 n)+136*Nat.clog 2 n)) +
          Q.query*(w*(6*(l+1))) + Q.localOp*(w*(12*(l+1)+4)+w*6) +
          pairWidth n a*attempts n (a+2) +
          (4*attempts n (a+2)+2*w+2) + (4*attempts n (a+2)+2*w+2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcost
        (Nat.mul_le_mul_left (pairWidth n a) h.seeds)) (h.outputs.trans h.ticks)) h.ticks
    _ = _ := by unfold Tariff.rate overhead; ring

theorem Book.Fits.at_price {n a l w writes : ℕ} {z : Book}
    (h : Book.Fits n a l w writes z) (Q : Tariff) {t : ℝ} (ht : (w:ℝ) ≤ t) :
    (z.1.1:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*t ∧
    (z.1.2:ℝ) ≤ ((12*(l+1)+4:ℕ):ℝ)*t ∧
    (Book.total Q n a writes z:ℝ) ≤ ((Q.rate (Nat.clog 2 n) l+4:ℕ):ℝ)*t+overhead n a := by
  have lift {x c : ℕ} (hx : x ≤ w*c) : (x:ℝ) ≤ (c:ℝ)*t := by
    have hc : (x:ℝ) ≤ (c:ℝ)*(w:ℝ) := by
      exact_mod_cast (hx.trans_eq (Nat.mul_comm w c))
    exact hc.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine ⟨lift h.script_counts.1,lift h.script_counts.2,?_⟩
  have hb : (Book.total Q n a writes z:ℝ) ≤
      ((Q.rate (Nat.clog 2 n) l+4:ℕ):ℝ)*(w:ℝ)+overhead n a := by
    exact_mod_cast (h.bound Q)
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl)

end PathPrinting.Forest.Arbor
