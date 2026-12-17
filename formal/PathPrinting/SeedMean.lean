module

public import PathPrinting.HashWalk

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open Hash

theorem visit_avg {S D : Type} [Fintype S] (move : D → Equiv.Perm S)
    {L : ℕ} (w : Fin L → D) (j : Fin L) (g : S → ℝ) :
    avg (fun x => g (visit move x w j)) = avg g := by
  induction L with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · calc
        avg (fun x => g (visit move x w k.succ)) =
            avg (fun x => g (visit move x (Fin.tail w) k)) := by
              simpa [visit] using
                avg_equiv (move (w 0)) (fun x => g (visit move x (Fin.tail w) k))
        _ = avg g := ih (Fin.tail w) k

theorem seed_avg {u r z stride L : ℕ} (e : Torus u ≃ Seed r × Bits z)
    (j : Fin L) (g : Seed r → ℝ) :
    avg (fun w : Coins u stride L => g (seeds e w j)) = avg g := by
  calc
    avg (fun w : Coins u stride L => g (seeds e w j)) =
        avg (fun w : (Fin L → Fin stride → Coin) × Torus u =>
          g (seeds e (w.2, w.1) j)) := by
            symm
            exact avg_equiv (Equiv.prodComm (Fin L → Fin stride → Coin) (Torus u))
              (fun w : Coins u stride L => g (seeds e w j))
    _ = avg (fun w : Fin L → Fin stride → Coin =>
          avg (fun x : Torus u => g (seeds e (x, w) j))) := avg_prod _
    _ = avg (fun _ : Fin L → Fin stride → Coin =>
          avg (fun x : Torus u => g (e x).1)) := by
            congr 1
            funext w
            exact visit_avg (replay (command u) stride) w j (fun x => g (e x).1)
    _ = avg (fun x : Torus u => g (e x).1) := avg_const _
    _ = avg (fun x : Seed r × Bits z => g x.1) :=
      avg_equiv e (fun x : Seed r × Bits z => g x.1)
    _ = avg (fun x : Seed r => avg (fun _ : Bits z => g x)) := avg_prod _
    _ = avg g := by simp only [avg_const]

end PathPrinting.SeedWalk
