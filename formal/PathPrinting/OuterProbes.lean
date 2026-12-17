module

public import PathPrinting.OuterMenu
public import PathPrinting.OuterHard

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

/-- The scale search, one calibration for the selected grid, and its retries. -/
def cutCap {n : ℕ} (w b : ℕ) (P : Settings) (d : Fin n → ℕ) : ℕ :=
  let h := bits b
  (b+1)*ceiling P +
    (ceiling P+h*(bitsBound w h+(grid n w 1 b).calls*(dial P d (Fin.last P.clocks)).stride))

/-- A middle call can use any page, including on an erroneous cut branch. -/
def midCap {n : ℕ} (w b : ℕ) (P : Settings) (d : Fin n → ℕ) : ℕ :=
  Finset.univ.sup (fun e : Tag b => Portal.cap (page w b e) P d)

private theorem stride_le {n : ℕ} (P : Settings) (d : Fin n → ℕ) (i : Fin (P.clocks+1)) :
    (dial P d i).stride ≤ (dial P d (Fin.last P.clocks)).stride := by
  have hl : i.val ≤ (Fin.last P.clocks).val := Nat.le_of_lt_succ i.isLt
  have ht : Schedule.tick i ≤ Schedule.tick (Fin.last P.clocks) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hl)
  unfold Dial.stride dial Schedule.steps
  dsimp only
  gcongr
  exact Nat.clog_mono_right 2 (Nat.mul_le_mul_right _ ht)

theorem Menu.runs {n w b : ℕ} [NeZero n] (z : Menu n w b) (P : Settings)
    (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) :
    (z.engine P d G).Runs (Shot G d) (cutCap w b P d) (midCap w b P d) := by
  constructor
  · intro x y
    let A := ceiling P +
      bits b*(bitsBound w (bits b)+(grid n w 1 b).calls*(dial P d (Fin.last P.clocks)).stride)
    let next (i : ℕ) : Paid (Option (Tag b × Fin n × Fin n)) :=
      match select w b i with
      | none => ret none
      | some e => z.probe P d G x y e
    change Builds (Shot G d) ((gauge P d G x y b).seq next) ∧
      Bound ((gauge P d G x y b).seq next) ((b+1)*ceiling P+A)
    have hnext (i : ℕ) : Builds (Shot G d) (next i) ∧ Bound (next i) A := by
      cases h : select w b i with
      | none =>
        simp only [next,h]
        exact ⟨Builds.ret _ _,ret_bound _ _⟩
      | some e =>
        simp only [next,h,Menu.probe]
        have hcal : Builds (Shot G d) (P.calibrate G d x y (reach n w b*height e)) := by
          obtain ⟨q,hq⟩ := reach_binary (show BinaryHeight (height e) from ⟨e.val,rfl⟩) n w b
          rw [hq]
          exact Shot.calibrate P G d x y q
        have hr (j : Fin (P.clocks+1)) :=
          (z.boundary e).runs (dial P d j) G x y (bits b)
        refine ⟨hcal.seq fun a => (hr a.1).1.send _,?_⟩
        exact (calibration_bound P G d x y _).seq fun a => ((hr a.1).2.send _).weaken
          (Nat.mul_le_mul_left _ (Nat.add_le_add (grid_tape hw hn (z.boundary e))
            (Nat.mul_le_mul_left (grid n w 1 b).calls (stride_le P d a.1))))
    obtain ⟨hb,hk⟩ := gauge_runs P d G x y b
    exact ⟨hb.seq fun i => (hnext i).1,hk.seq fun i => (hnext i).2⟩
  · intro e x y a b'
    rw [z.middle_eq P d G x y e a b']
    obtain ⟨hb,hk⟩ := solve_runs (z.portal e) P d G x y a b' ⟨e.val,rfl⟩
    exact ⟨hb,hk.weaken (Finset.le_sup
      (f := fun t : Tag b => Portal.cap (page w b t) P d) (Finset.mem_univ e))⟩

end PathPrinting.Blocks.Outer
