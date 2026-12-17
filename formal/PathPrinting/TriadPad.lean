module

public import PathPrinting.MaskLevel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

open SeedWalk

theorem Layer.prefix {q t a : ℕ} {I : Type} {b : (Fin q → Bool) → I → Bool}
    {r ν δ : ℝ} (h : Layer b r ν δ a) (hle : q ≤ t) :
    Layer (fun z : Fin t → Bool => b (fun j => z (Fin.castLE hle j))) r ν δ a := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  let e : ((Fin q → Bool) × (Fin k → Bool)) ≃ (Fin (q + k) → Bool) :=
    Fin.appendEquiv q k
  have hp (S : Set (Fin q → Bool)) :
      chance {z : Fin (q + k) → Bool | (fun j => z (Fin.castLE hle j)) ∈ S} =
        chance S := by
    rw [chance_avg, chance_avg, ← avg_equiv e, avg_prod]
    congr 1
    funext x
    have hfirst (y : Fin k → Bool) : (fun j => e (x, y) (Fin.castLE hle j)) = x := by
      funext j
      exact Fin.append_left' x y j
    simp only [Set.mem_ofPred_eq, hfirst, avg_const]
  refine ⟨h.rate, h.rel, h.risk, ?_, ?_⟩
  · intro i
    exact (hp {z | b z i = false}).le.trans (h.stays i)
  · intro s
    exact (hp {z | ¬ |((hits b z s).card : ℝ) - (1-r)*s.card| ≤ a+ν*s.card}).le.trans
      (h.tail s)

end PathPrinting.Blocks.Thin
