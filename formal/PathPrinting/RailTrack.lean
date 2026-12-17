module

public import PathPrinting.RailPoint

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity SimpleGraph

variable {r q b n : ℕ}

private theorem track_prefix (x : Board r q b) (w : Row r) (j : Fin (q+1)) :
    ∃ p : (graph x (n := n)).Walk (rail w 0 0) (rail w j (twist x w j)),
      p.IsPath ∧ p.length = j.val ∧
        ∀ u ∈ p.support, ∃ k a, u = rail w k a ∧ k.val ≤ j.val := by
  induction j using Fin.induction with
  | zero =>
    rw [twist_left]
    refine ⟨Walk.nil, by simp, rfl, ?_⟩
    intro u hu
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact ⟨0, 0, hu, le_rfl⟩
  | succ i ih =>
    obtain ⟨p, hp, hlen, hs⟩ := ih
    have ha : (graph x).Adj (rail (n := n) w i.castSucc (twist x w i.castSucc))
        (rail w i.succ (twist x w i.succ)) := by
      rw [twist_step]
      exact adj.mpr (Or.inl (Link.step w i _))
    have hfresh : rail w i.succ (twist x w i.succ) ∉ p.support := by
      intro hu
      obtain ⟨k, a, he, hk⟩ := hs _ hu
      have hj := (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).2).1
      have hv := congrArg Fin.val hj
      simp only [Fin.val_succ, Fin.val_castSucc] at hv hk
      omega
    refine ⟨p.concat ha, hp.concat hfresh ha, ?_, ?_⟩
    · rw [Walk.length_concat, hlen, Fin.val_castSucc, Fin.val_succ]
    · intro u hu
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | hu
      · obtain ⟨k, a, he, hk⟩ := hs u hu
        exact ⟨k, a, he, hk.trans (by simp)⟩
      · exact ⟨i.succ, twist x w i.succ, hu, le_rfl⟩

theorem track_path (x : Board r q b) (w : Row r) (hw : Full x w) :
    ∃ p : (graph x (n := n)).Walk (rail w (endAt q false) 0) (rail w (endAt q true) 0),
      p.IsPath ∧ p.length = q ∧ ∀ u ∈ p.support, ∃ j a, u = rail w j a := by
  have hr : twist x w (Fin.last q) = 0 := by
    rw [twist_right]
    simpa using hw w
  have h := track_prefix (n := n) x w (Fin.last q)
  rw [hr] at h
  obtain ⟨p, hp, hlen, hs⟩ := h
  refine ⟨p, hp, hlen, ?_⟩
  intro u hu
  obtain ⟨j, a, he, _⟩ := hs u hu
  exact ⟨j, a, he⟩

end PathPrinting.Hidden.Rail
