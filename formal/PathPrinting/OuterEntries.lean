module

public import PathPrinting.OuterLive
public import PathPrinting.OuterSeats
public import PathPrinting.OuterClock
public import PathPrinting.OuterProbes
public import PathPrinting.PortalTick

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

def slice (b : ℕ) := 2^(50*bits b)
def fuel (w b : ℕ) := Engine.duration (slice b) (levels w b)+2
def bill (w b l : ℕ) (M : ℝ) := (base w b:ℝ)^1024*Real.sqrt (l*M)
def deadline (w b K : ℕ) (M : ℝ) := ⌈bill w b K M⌉₊

abbrev Writer (n w b : ℕ) (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) :=
  Scribe.Timed (Shot G d) (Fin n) (Work (Fin n) (Tag b) (State n w b (equipment n w b)))

variable {n w b : ℕ} [NeZero n] {d : Fin n → ℕ} {G : SimpleGraph (Fin n)}

def run (code : Writer n w b d G) (s t : Fin n) (K : ℕ) (M : ℝ) :=
  Engine.output code (slice b) (levels w b) s t (deadline w b K M)

theorem Menu.install (z : Menu n w b) (d : Fin n → ℕ) (G : SimpleGraph (Fin n))
    (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) :
    ∃ code : Writer n w b d G, (z.engine (equipment n w b) d G).Installed code := by
  apply (z.runs (equipment n w b) d G hn hw).install
  intro e x y a t u
  exact program_builds (z.portal e) _ d G x y a t ⟨e.val,rfl⟩ u

theorem Menu.live (z : Menu n w b) (d : Fin n → ℕ) (G : SimpleGraph (Fin n))
    (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) :
    Finite {t // Live z (equipment n w b) d G t} ∧
    Nat.card {t // Live z (equipment n w b) d G t} ≤ 2^(2300*(w+1)*bits b^2) := by
  have hh : 8 ≤ bits b := by unfold bits; omega
  have hb : b+1 ≤ 2^bits b := (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by decide) (by unfold bits; omega))
  have hd : levels w b + 1 ≤ 2^(4*bits b) := by
    have ht : levels w b ≤ 2^(2+bits b+bits b) := by
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (grid_input hw)) hb
    have h₁ := Nat.one_le_pow (2+bits b+bits b) 2 (by decide)
    apply le_trans _ (Nat.pow_le_pow_right (by decide)
      (by omega : 2+bits b+bits b+1 ≤ 4*bits b))
    rw [pow_succ]
    omega
  have hs : 2*levels w b+1 ≤ 10*(w+1)*bits b := by
    unfold levels bits
    ring_nf
    omega
  apply work_bits _ _ _ hh
    (by simpa only [Fintype.card_fin] using grid_input hn)
    (by simpa only [Tag,Fintype.card_fin] using hb)
    hd hs (lim_le hn hw) (fun e => stage_finite (page w b e) n _)
  intro e
  exact stage_bits (Sheet.fit hn hw (height_le e) ⟨e.val,rfl⟩) (clocks_fit n w b)

end PathPrinting.Blocks.Outer
