module

public import PathPrinting.PayRow
public import PathPrinting.LightStage
public import PathPrinting.SortLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Confidence Balls Paid

local instance payLightOption {E : Type} : MeasurableSpace (Option E) := ⊤

variable {V : Type} [Fintype V] {G D : SimpleGraph V} (C : Dial V) (hd : D ≤ G)
  {Q : Pricing} {L : ℕ}

theorem screen_with (h : C.Probes Q D L) (q : ℕ) (hq : q ≤ L) (x y u v : V) (ρ : ℝ) :
    Builds Q (screening C.P C.c (2^q) C.i D x y u v ρ) := by
  unfold screening
  have hh : HeightAt (2^q) L := ⟨q,rfl,hq⟩
  exact (C.shared_with h hh x v).seq fun _ => (C.shared_with h hh u y).send _

include hd

theorem screen_code (q : ℕ) (x y u v : V) (ρ : ℝ) :
    Builds (Shot G C.c) (screening C.P C.c (2^q) C.i D x y u v ρ) :=
  C.screen_with (C.tickets hd q).base q le_rfl x y u v ρ

theorem row_code (hp : 0 < C.P.shots) (k : ℕ) (x y : V) (j n fee : ℕ) :
    Subsidy (Shot G C.c) k (n*C.stride) (C.row D x y j n fee) := by
  classical
  unfold row
  exact Subsidy.row (C.edge_takes hd hp j x y) k n fee

theorem orderedRow_code (hp : 0 < C.P.shots) {k : ℕ} (hk : 0 < k)
    (x y : V) (j n keep fee : ℕ) :
    Subsidy (Shot G C.c) k (n*C.stride) (C.orderedRow D x y j n keep fee) := by
  unfold orderedRow
  apply (C.row_code hd hp k x y j n fee).seq (b := 0)
  exact fun d => (Subsidy.paid (C.bypassCounts_code hd j d) hk).send _

theorem selection_code (hp : 0 < C.P.shots) {k : ℕ} (hk : 0 < k)
    (x y : V) (j n keep fee : ℕ) :
    Subsidy (Shot G C.c) k (n*C.stride) (C.selection D x y j n keep fee) := by
  rw [← C.orderedRow_eq hp]
  exact (C.orderedRow_code hd hp hk x y j n keep fee).send _

end PathPrinting.Electrical.Dial
