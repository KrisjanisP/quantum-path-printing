module

public import PathPrinting.TimedProbe

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Schedule

theorem scale_prefix {Ω : Type} {q : Menu Ω} {b : ℕ}
    (f : Fin (b+1) → Ω → ℝ) (d : Fin (b+1) → Ω → ℕ)
    (h : ∀ i, Tree q (fun e => (f i e,d i e)) (d i)) :
    Tree q (fun e => (chosenScale (fun i => f i e),
      prefixWork (fun i => f i e) (fun i => d i e)))
      (fun e => prefixWork (fun i => f i e) (fun i => d i e)) := by
  have ht := Tree.first (f := fun i e => -f i e) (d := d)
    (fun i => (h i).map (fun a => (-a.1,a.2))) (-(1/2))
  have hg := ht.map (fun z => ((2 * 2^(z.1.getD (Fin.last b)).val : ℕ), z.2))
  have he (e : Ω) :
      (first (K := b) (fun u => -f u.1 e) (-(1/2))).getD (Fin.last b) =
        crossing (fun i => f i e) := crossing_first (fun i => f i e)
  simpa only [he,chosenScale,prefixWork] using hg

/-- The two nested adaptive scans read only the scale prefix through
the first threshold crossing and each scale's own calibration prefix. -/
theorem scale_tree (K J n : ℕ) :
    Tree (menu (Scales K) J n) (fun e => (choose e,cost n e)) (cost n) :=
  scale_prefix (b := scaleCap K) (q := menu (Scales K) J n)
    (fun i e => reading (e i)) (fun i e => powers n (e i)) (fun i => reading_tree i J n)

theorem timed_scale (K J n M : ℕ) :
    Tree (menu (Scales K) J n) (fun e =>
      if cost n e ≤ M then (some (choose e),cost n e) else (none,M))
      (fun e => min (cost n e) M) :=
  (scale_tree K J n).interrupt M

end PathPrinting.Forest.Terminal
