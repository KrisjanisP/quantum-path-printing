module

public import PathPrinting.SharedRoot
public import PathPrinting.SharedBanks

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid SimpleGraph Ten

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V}
  {R : Rules} {g n : ℕ} {β α : ℝ} (S : Socket G I) (c : V → ℕ)
  (h : Public R g n β α) (s t : V) (a : Fetch V I) (K : ℕ) (M : ℝ)

/-- The first bank is the pending source write, with elapsed time zero.
No reference slot list or witness is an input to this execution. -/
def journal :=
  replay (Mounted.observer S c) (agenda S c h s t a)
    (reset (2*(driver R g n).depth) (timer R g n K M))

def Accounted (p : Paid ((Option Bool × List V) × ℕ × ℕ × ℕ)) (cap : ℕ) :=
  ∀ z ∈ p.support, z.1.2.1 ≤ 4*z.2+1 ∧ z.1.2.2.1 + z.1.2.2.2 ≤ z.2 ∧ z.2 ≤ cap

include h in
theorem journal_bound : Accounted (journal S c h s t a K M) (ceiling n K M) := by
  rw [journal,replay_eq]
  intro z hz
  obtain ⟨he,hc,hm⟩ := Scribe.absolute_bound _ _ _ _ _ _ (Nat.zero_le _) z hz
  exact ⟨he,hc,(Nat.le_add_left _ _).trans (hm.trans (h.timer_le_ceiling K M))⟩

include h in
theorem journal_law (hn : Fintype.card V = n) (ha : Numbering G a S.slot)
    (l : List I) (hl : ∀ i, i ∈ l) :
    (journal S c h s t a K M).send Prod.fst =
      stretch (exchange n) ((driver R g n).program (1/256) G c s t l a K M) := by
  rw [journal,replay_eq,Scheme.program,hn]
  exact agenda_reference S c h s t a ha l hl _ _

include h in
theorem journal_success (hn : Fintype.card V = n) (ha : Numbering G a S.slot)
    (l : List I) (hl : ∀ i, i ∈ l) {W : ℝ}
    (hs : Service (driver R g n) G c s t l a K M (quote n 0 0 1 K M)
      (quote n 0 0 1 (G.dist s t) W) ((n:ℝ)^(-α))) :
    Meets (journal S c h s t a K M) (fun z => Forest.Printed G s t z.1)
      (successPrice n (G.dist s t) W) ((n:ℝ)^(-α)) := by
  rw [← meets_send_iff _ Prod.fst (Forest.Printed G s t),journal_law S c h s t a K M hn ha l hl]
  exact hs.2.stretch _

end PathPrinting.Electrical.Spool
