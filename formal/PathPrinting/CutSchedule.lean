module

public import PathPrinting.CutScript
public import PathPrinting.OffsetTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam.Bench
open Physical Schedule Ten

variable {V A : Type} [Fintype V] {G D : SimpleGraph V} {u p r l : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)

/-- Refinement of the two scripts used by a walk. Both expanded programs
start and finish with the same blank mask register. The filter cost counts
the additional gates within a copy, not the remaining local permutations. -/
def Installed (a : Cuts G D) (x y : V) (w : ℕ) (s : Setting) :=
  let e := bus b.label p s.q
  let H := head b.room e x y (a.wire b.label)
  let R := Reader.build H B x
  let m := Cuts.movePlan B e x R.home
  let t := Cuts.batchPlan B e x R.home
  let bill := ((engine s.valid s.a).val.wired le_rfl (H.step B O x) (b.scratch s.J s.a)).2.1
  (∀ on z, a.perform b.label B e x O on m (z,a.blank b.label) =
    ((Physical.Script.run R.move O).2.2 on z,a.blank b.label)) ∧
  (∀ on z, a.perform b.label B e x O on t (z,a.blank b.label) =
    ((Physical.Script.run (B.batchScript e x (a.wire b.label) R.home) O).2.2 on z,
      a.blank b.label)) ∧
  bill.turns = w ∧ s.deleted = a.edges.length ∧
  localCost u (w,.walk s) = bill.writes + bill.hadamards + bill.toggles +
    (bill.turns * a.cost b.label m + a.cost b.label t)

theorem install (a : Cuts G D) (x y : V) (s : Setting) (hs : s.deleted = a.edges.length) :
    b.Installed a x y (steps s.J s.a) s := by
  simp only [Installed,Setting.wired,Setting.bill_turns,Cuts.perform_clean,Cuts.erase_move,
    Cuts.erase_batch,Cuts.batch_cost,Cuts.move_cost]
  refine ⟨fun _ _ => rfl,fun _ _ => trivial,trivial,hs,?_⟩
  rw [localCost,Setting.localCost,hs]
  ring

variable {z : Bounds}

/-- Inspect the operands themselves at the operation boundary. -/
def Expansion : {X : Type} → {μ : PMF X} → {w : ℕ} → (Menu P z).Item X μ w → Prop
  | _,_,_,.inl ⟨.probe C _ _ x y q i,t⟩ =>
    b.Installed t.cuts x y (steps (tick i.1) C.bits) ⟨i.1,C.bits,q,t.cuts.edges.length⟩
  | _,_,_,.inl ⟨.edge C _ _ x y q i,t⟩ =>
    b.Installed t.cuts x y (steps (tick i) C.bits) ⟨i,C.bits,q,t.cuts.edges.length⟩
  | _,_,_,.inr (.sample _ C _ x y _ q t) =>
    b.Installed t.cuts x y (steps (tick C.i) C.P.bits) ⟨C.i,C.P.bits,q,t.cuts.edges.length⟩
  | _,_,_,.inl ⟨.flip,_⟩ | _,_,_,.inr (.verify _ _) => True

theorem expansion {X μ w} (op : (Menu P z).Item X μ w) : b.Expansion op := by
  rcases op with ⟨(⟨C,D,hd,x,y,q,i⟩|⟨C,D,hd,x,y,q,i⟩|_),t⟩ | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
  · exact b.install t.cuts x y ⟨i.1,C.bits,q,_⟩ rfl
  · exact b.install t.cuts x y ⟨i,C.bits,q,_⟩ rfl
  · trivial
  · exact b.install t.cuts x y ⟨C.i,C.P.bits,q,_⟩ rfl
  · trivial

theorem record_install [DecidableEq V] {R : Rules} {g n : ℕ} {β α : ℝ}
    (q : Circuits R n) (h : Public R g n β α) (s t : V) (K : ℕ) (M : ℝ) (x : Scratch R n) :
    ∀ v ∈ (b.record q h s t K M x).support, ∀ e ∈ v.1.2,
      ∃ (X : Type) (μ : PMF X) (op : (Menu P (box R n)).Item X μ e.1),
        settingOf P X μ e.1 op = e.2 ∧ b.Expansion op := by
  apply (b.kit (box R n)).record_all (settingOf P) _
    (fun w a => ∃ (X : Type) (μ : PMF X) (op : (Menu P (box R n)).Item X μ w),
      settingOf P X μ w op = a ∧ b.Expansion op)
  exact fun op => ⟨_,_,op,rfl,b.expansion op⟩

end PathPrinting.Electrical.Beam.Bench
