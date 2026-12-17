module

public import PathPrinting.BallCalibration
public import PathPrinting.TreePrefix

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Schedule Finset

def readMenu (P : Settings) : Menu (Index P.clocks → ℝ) where
  Index := Index P.clocks
  Answer _ := ℝ
  read i e := e i
  price i := P.shots * steps (tick i.1) P.bits

theorem report_tree (P : Settings) :
    Tree P.readMenu P.report (fun e => (P.report e).2) := by
  let d : Fin (P.clocks+1) → ℕ := fun i => P.shots * steps (tick i) P.bits
  let j := fun e : Index P.clocks → ℝ => first e (P.θ/2)
  let cost := fun e : Index P.clocks → ℝ =>
    ∑ i ∈ Iic ((j e).getD (Fin.last P.clocks)), d i
  have hr (i : Fin (P.clocks+1)) :
      Tree P.readMenu (fun e => (e (i,false),d i)) (fun _ => d i) := by
    exact (Tree.ask (q := P.readMenu) (i,false)).map (fun a => (a,d i))
  have hf : Tree P.readMenu (fun e => (j e,cost e)) cost := by
    have hj (e : Index P.clocks → ℝ) :
        first (K := P.clocks) (fun z => e (z.1,false)) (P.θ/2) =
          first e (P.θ/2) := by
      have ha : accepted (fun z => e (z.1,false)) (P.θ/2) =
          accepted e (P.θ/2) := by
        ext i
        simp [accepted]
      simp only [first,ha]
    simpa only [j,cost,hj] using (Tree.first hr (P.θ/2))
  let next : (Option (Fin (P.clocks+1)) × ℕ) →
      (Index P.clocks → ℝ) → Reading P × ℕ := fun x e =>
    let i := x.1.getD (Fin.last P.clocks)
    ((i,e (i,true)),x.2 + d i)
  have hn (x : Option (Fin (P.clocks+1)) × ℕ) :
      Tree P.readMenu (next x) (fun _ => d (x.1.getD (Fin.last P.clocks))) := by
    exact (Tree.ask (q := P.readMenu) (x.1.getD (Fin.last P.clocks),true)).map
      (fun a => ((x.1.getD (Fin.last P.clocks),a),x.2 + d (x.1.getD (Fin.last P.clocks))))
  have hb := Tree.bind next (fun x _ => d (x.1.getD (Fin.last P.clocks))) hf hn
  have he (e : Index P.clocks → ℝ) :
      cost e + d ((j e).getD (Fin.last P.clocks)) =
        work P.bits 1 P.shots ((j e).getD (Fin.last P.clocks)) := by
    let i := (j e).getD (Fin.last P.clocks)
    have hs : cost e = P.shots * (∑ z ∈ range (i.val+1), steps (tick z) P.bits) := by
      dsimp only [cost]
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun z _ => z.val)
      · intro z hz
        have hle : z ≤ i := mem_Iic.mp hz
        exact mem_range.mpr (Nat.lt_succ_of_le hle)
      · intro a _ b _ hab; exact Fin.ext hab
      · intro z hz
        have h := mem_range.mp hz
        have hi := i.isLt
        exact ⟨⟨z,by omega⟩,mem_Iic.mpr (Nat.le_of_lt_succ h),rfl⟩
      · intro z _; rfl
    rw [hs,work,Nat.mul_add,one_mul]
  convert hb using 1
  · funext e
    simp only [next, report, j]
    rw [he e]
  · funext e
    simp only [report]
    exact (he e).symm

end PathPrinting.Balls.Settings
