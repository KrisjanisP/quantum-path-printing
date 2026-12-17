module

public import PathPrinting.CrossMeter
public import PathPrinting.BandClock

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow Electrical Balls Paid
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
    {H M : ℕ} {a ε T : ℝ} {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}

/-- Positive comparisons certify a finite upper bound. Negative
comparisons certify a strict lower bound, including disconnection. -/
def Test (D : SimpleGraph V) (u v : V) (H : ℝ) (b : Bool) : Prop :=
  if b then ∃ r, IsResistance D u v r ∧ r ≤ 2*H
  else ∃ r, H < r ∧ ResistanceGE D u v r

theorem test_spec (hne : u ≠ v) (hh : 1 ≤ H) (he : ε < 1/24)
    (ha : Accurate D u v H ε a) : Test D u v H (decide (5/12 < a)) := by
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  by_cases h : 5/12 < a
  · simp only [Test,decide_eq_true h,↓reduceIte]
    have hc : D.Reachable u v := by
      by_contra hn
      linarith [(abs_le.mp (ha.2 hn)).2]
    obtain ⟨r,hr,_⟩ := resistance_le_dist hne hc
    exact ⟨r,hr,(Decisions.threshold_decision H r a hH hr.1.le
      ((ha.1 _ hr).trans_lt he)).1 h⟩
  · simp only [Test,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
    apply ha.strict hH hne hH
    have hv : (H:ℝ)/(H+H) = 1/2 := by field_simp; ring
    rw [hv]
    linarith

def ask (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (u v : V) : Paid Bool :=
  (P.shared c H i D u v).send fun a => decide (5/12 < a)

theorem ask_meets (h : Tuned G x y c M P i T) (hd : D ≤ G) (hne : u ≠ v)
    (hh : 1 ≤ H) (hl : H ≤ M) (he : 5*P.θ < 1/24)
    (hu : ClockReuse.Ball G x u M) (hv : ClockReuse.Ball G x v M) :
    Meets (ask P c H i D u v) (Test D u v H) T P.η :=
  (h.read hd hh hl hu hv).send fun _ ha => test_spec hne hh he ha

theorem Test.yes {H : ℝ} (h : Test D u v H true) : D.Reachable u v := by
  obtain ⟨r,hr,_⟩ := h
  by_contra hn
  linarith [hr.2.2 (r+1) (resistanceGE_unreachable hn (by linarith [hr.1]))]

theorem Test.forced {H : ℝ} {b : Bool} (h : Test D u v H b)
    (p : D.Walk u v) (hp : (p.length:ℝ) ≤ H) : b = true := by
  cases b with
  | true => rfl
  | false =>
    obtain ⟨_,hr,he⟩ := h
    obtain ⟨_,ht,hd⟩ := resistance_le_dist he.distinct p.reachable
    exact (hr.not_ge ((ht.2.2 _ he).trans (hd.trans ((Nat.cast_le.mpr (dist_le p)).trans hp)))).elim

end PathPrinting.Blocks
