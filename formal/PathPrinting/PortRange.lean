module

public import PathPrinting.PortAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph GraphFlow Forest Balls Slots Ten

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p g n : ℕ} {R : Rules} {β α : ℝ} {a : Fetch V (Fin (2^p))}

/-- In the matched model every original slot fits the actual capacity,
not just the larger register bound. The order pays for all vertices
at the hard deadline; the joint event uses only the source component. -/
def Spool.Matched (R : Rules) (g n : ℕ) (β α : ℝ) (P : Ports G p)
    (s t : V) (a : Fetch V (Fin (2^p))) :=
  let c := fun _ : V => 2^p
  let M := (2:ℝ)^p*n
  let W := (2:ℝ)^p*(zone G s).card
  Capacity G c ∧ Numbering G a P.atPort ∧
  ∃ r : Spool.Writer R g n G c (Fin (2^p)),
    Spool.Transmits (Socket.ports P) c s t a r ∧
    Spool.Fits V (Fin (2^p)) R g n n M ∧
    Observer.Covered (Spool.history r n M) (ceiling n n M) ∧
    ∀ w : G.Walk s t, w.IsPath → DeletionCount w β →
      w.length = G.dist s t ∧ Spool.Delivers r n M s t W α

theorem Ten.Public.matched (h : Public R g n β α) (hn : Fintype.card V = n)
    (P : Ports G p) (hlo : 2 ≤ 2^p) (hhi : 2^p ≤ 2*n)
    (hc : ∀ v, ports G v ≤ 2^p) (ha : Numbering G a P.atPort) (s t : V) :
    Spool.Matched R g n β α P s t a := by
  let c := fun _ : V => 2^p
  let M := (2:ℝ)^p*n
  have hcap : Capacity G c := ⟨fun _ => hlo,hc⟩
  obtain ⟨r,hr,hall⟩ := h.port_runs G c s t (Socket.ports P) a hn ha
  have hi : Fintype.card (Fin (2^p)) ≤ 2^size n := by
    rw [Fintype.card_fin]
    exact hhi.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (logs h.order).2.1))
  have hm : M ≤ 2*(n:ℝ)^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
  have he : OnePin.mass (cut G s (weight c)) = (2:ℝ)^p*(zone G s).card := by
    unfold weight
    rw [terminal_mass]
    simp [c,Finset.sum_const,mul_comm]
  have hw : OnePin.mass (cut G s (weight c)) ≤ M := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_univ (zone G s)).trans hn.le)
      (by positivity)
  obtain ⟨hb,hf,hs⟩ := hall n M
  refine ⟨hcap,ha,r,hr,hf hi le_rfl hm,hb,?_⟩
  intro w hp hd
  have hk := (SimpleGraph.dist_le w).trans (hp.length_lt.le.trans hn.le)
  simpa only [he] using hs w hp hd hcap hw hm hk

end PathPrinting.Electrical
