module

public import PathPrinting.PayRun
public import PathPrinting.BallWorkLaw
public import PathPrinting.StreamPower

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Schedule Paid SimpleGraph

namespace Shot

/-- In the shot menu a unit request can only be an endpoint bit:
even the smallest finite walk schedule has at least three powers. -/
def counters (w : ℕ) : ℕ × ℕ := if w = 1 then (0,1) else (w,0)

theorem walk_counters {J : ℕ} (hj : 2 ≤ J) (a : ℕ) :
    counters (steps J a) = (steps J a,0) := by
  have hl := (Slots.precisionStages_bounds J a hj).1
  have he : 4 ≤ J*(a+2) := by nlinarith
  rw [counters,steps,Comparison.walk_steps,ite_eq_right (by omega)]

variable {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → ℕ)

def observer : Observer (Shot G c) where
  read {X p w} _ := p.map fun x => (x,counters w)
  law _ := by rw [PMF.map_comp]; exact PMF.map_id _
  bound {X p w} _ z hz := by
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    by_cases hw : w = 1 <;> simp [counters,hw]

theorem probe_count (P : Balls.Settings) (D : SimpleGraph V) (hd : D ≤ G) (x y : V)
    (q : ℕ) (i : Index P.clocks) :
    (observer G c).read (.probe P D hd x y q i) =
      (P.coin D c x y (2^q) i).toPMF.map fun b => (b,steps (tick i.1) P.bits,0) := by
  simp only [observer,walk_counters (tick_ge _)]

theorem edge_count (P : Balls.Settings) (D : SimpleGraph V) (hd : D ≤ G) (x y : V)
    (q : ℕ) (i : Fin (P.clocks+1)) :
    (observer G c).read (.edge P D hd x y q i) =
      (bandEdges P c (2^q) i D x y).map fun e => (e,steps (tick i) P.bits,0) := by
  simp only [observer,walk_counters (tick_ge _)]

theorem flip_count :
    (observer G c).read .flip = (Forest.uniformSymbol Bool).map fun b => (b,0,1) := rfl

end Shot

namespace Scheme
variable {V I S : Type} [Fintype V] {G : SimpleGraph V} {c : V → ℕ}

def ledger (C : Scheme) (r : TimedState G c S) (n K : ℕ) (M : ℝ) :=
  (Shot.observer G c).execute r (Script.fuel (2*C.depth)+1) none
    (exchange n*C.deadline (1/256) (Fintype.card V) K M)

theorem ledger_law (C : Scheme) (r : TimedState G c S) (n K : ℕ) (M : ℝ) :
    (C.ledger r n K M).send Prod.fst = C.launch r n K M :=
  (Shot.observer G c).execute_law r _ _ _

variable [DecidableEq V] {s t : V} {slots : List I} {read : Fetch V I} {n K : ℕ}
  {M W α : ℝ} {C : Scheme} {r : TimedState G c S}

theorem Implements.covered (h : C.Implements G c s t slots read n r)
    (hb : Bound (C.launch r n K M) (ceiling n K M)) :
    Observer.Covered (C.ledger r n K M) (ceiling n K M) := by
  rw [← ledger_law] at hb
  intro z hz
  exact ⟨((Shot.observer G c).execute_bound r h.within _ _ _ z hz).1,
    hb _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩)⟩

def Reports (C : Scheme) (r : TimedState G c S) (n K : ℕ) (M : ℝ) (s t : V) (W α : ℝ) :=
  Observer.Covered (C.ledger r n K M) (ceiling n K M) ∧
    Meets (C.ledger r n K M) (fun z => Forest.Printed G s t z.1)
      (successPrice n (G.dist s t) W) ((n:ℝ)^(-α))

theorem Implements.reports (h : C.Implements G c s t slots read n r)
    (hs : Service C G c s t slots read K M (quote n 0 0 1 K M)
      (quote n 0 0 1 (G.dist s t) W) ((n:ℝ)^(-α))) :
    C.Reports r n K M s t W α := by
  obtain ⟨hb,hm⟩ := h.service hs
  rw [← ledger_law,meets_send_iff] at hm
  exact ⟨h.covered hb,hm⟩

end Scheme
end PathPrinting.Electrical
