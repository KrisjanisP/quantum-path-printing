module

public import PathPrinting.CutList
public import PathPrinting.PayClock

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Balls Schedule

/-- The public size parameter and the space for pending deletions.
Neither depends on a calibration reply. -/
structure Bounds where
  N : ℕ
  depth : ℕ

def Bounds.Room (b : Bounds) (P : Settings) :=
  P.bits ≤ 128*b.N ∧ P.clocks ≤ 128*b.N

variable {V : Type} {G D : SimpleGraph V} {b : Bounds}

/-- A walk's subgraph must be specified by a short list of pairs. -/
structure Permit (b : Bounds) (G D : SimpleGraph V) (P : Settings) (q : ℕ) where
  cuts : Cuts G D
  length : cuts.edges.length ≤ b.depth
  room : b.Room P
  height : q ≤ 5*b.N

structure Reserve (b : Bounds) (G D : SimpleGraph V) (P : Settings) where
  cuts : Cuts G D
  spare : cuts.edges.length < b.depth
  room : b.Room P

variable {P : Settings}

def Reserve.current (r : Reserve b G D P) {q : ℕ} (hq : q ≤ 5*b.N) :
    Permit b G D P q :=
  ⟨r.cuts,r.spare.le,r.room,hq⟩

def Reserve.deleted (r : Reserve b G D P) (e : D.edgeSet) {q : ℕ} (hq : q ≤ 5*b.N) :
    Permit b G (D.deleteEdges {e.val}) P q :=
  ⟨r.cuts.delete e.val,by rw [Cuts.delete_length]; exact r.spare,r.room,hq⟩

variable [Fintype V]

/-- The operands of single-shot numerical recipes. The subgraph and all
parameters are data. The ticket permits neither a zero height nor a
non-dyadic height, even in a continuation of probability zero. -/
inductive SensorOp (G : SimpleGraph V) (c : V → ℕ) : (X : Type) → PMF X → ℕ → Type where
  | probe (P : Settings) (D : SimpleGraph V) (hd : D ≤ G) (x y : V)
      (q : ℕ) (i : Index P.clocks) :
    SensorOp G c Bool (P.coin D c x y (2^q) i).toPMF (steps (tick i.1) P.bits)
  | edge (P : Settings) (D : SimpleGraph V) (hd : D ≤ G) (x y : V)
      (q : ℕ) (i : Fin (P.clocks+1)) :
    SensorOp G c (Option D.edgeSet) (bandEdges P c (2^q) i D x y) (steps (tick i) P.bits)
  | flip : SensorOp G c Bool (Forest.uniformSymbol Bool) 1

theorem SensorOp.available {c : V → ℕ} {X μ w} (h : Shot G c X μ w) :
    Nonempty (SensorOp G c X μ w) := by
  cases h with
  | probe P D hd x y q i => exact ⟨.probe P D hd x y q i⟩
  | edge P D hd x y q i => exact ⟨.edge P D hd x y q i⟩
  | flip => exact ⟨.flip⟩

theorem SensorOp.valid {c : V → ℕ} {X μ w} (o : SensorOp G c X μ w) :
    Shot G c X μ w := by
  cases o with
  | probe P D hd x y q i => exact .probe P D hd x y q i
  | edge P D hd x y q i => exact .edge P D hd x y q i
  | flip => exact .flip

def SensorOp.Ticket {c : V → ℕ} (b : Bounds) :
    {X : Type} → {μ : PMF X} → {w : ℕ} → SensorOp G c X μ w → Type
  | _,_,_,.probe P D _ _ _ q _ => Permit b G D P q
  | _,_,_,.edge P D _ _ _ q _ => Permit b G D P q
  | _,_,_,.flip => Unit

abbrev Rated (G : SimpleGraph V) (c : V → ℕ) (b : Bounds) (X : Type) (μ : PMF X) (w : ℕ) :=
  Σ o : SensorOp G c X μ w, o.Ticket b

/-- Restrict the recipe before choosing it. Two commands with the same
law and price may require different operand widths. -/
def Fare (G : SimpleGraph V) (c : V → ℕ) (b : Bounds) : Pricing :=
  fun X μ w => Nonempty (Rated G c b X μ w)

theorem Fare.calibrate (hr : b.Room P) (G : SimpleGraph V) (c : V → ℕ) (x y : V)
    {q : ℕ} (hq : q ≤ 5*b.N) : Builds (Fare G c b) (P.calibrate G c x y (2^q)) := by
  apply P.calibrate_builds
  intro i
  have t : Permit b G G P q := ⟨Cuts.root G,Nat.zero_le _,hr,hq⟩
  exact ⟨.mk (.probe P G le_rfl x y q i) t⟩

theorem Dial.rated (C : Dial V) (r : Reserve b G D C.P) :
    C.Tickets (Fare G C.c b) D (5*b.N) where
  base x y q hq := ⟨.mk (.probe C.P D r.cuts.le x y q (C.i,true)) (r.current hq)⟩
  deleted e x y q hq :=
    ⟨.mk (.probe C.P _ (r.deleted e hq).cuts.le x y q (C.i,true)) (r.deleted e hq)⟩
  edge x y q hq := ⟨.mk (.edge C.P D r.cuts.le x y q C.i) (r.current hq)⟩
  flip := ⟨.mk .flip ()⟩

end PathPrinting.Electrical
