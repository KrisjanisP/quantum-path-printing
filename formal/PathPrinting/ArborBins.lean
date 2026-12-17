module

public import PathPrinting.ArborSocket
public import PathPrinting.ArborScan

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Forest.Arbor

open Dialogue

variable {Ω V : Type} {q : Menu Ω} {F : ∀ i, Finset (q.Answer i)}

/-- One pool covers every starting vertex with the destination fixed. -/
theorem count_pool [Fintype V] {ask : V → V → Dialogue q (Option (V × V))}
    {B : ℕ} (h : ∀ x y, FitsSize F (ask x y) B) (y : V) (n : ℕ) :
    ∃ U, U.card ≤ 1 + n * (Fintype.card V * B + 1) ∧
      ∀ x, FitsPool F U (count ask y n x) := by
  induction n with
  | zero =>
    obtain ⟨U, hU, hu⟩ := FitsSize.stop F ((0, 0) : ℕ × ℕ)
    exact ⟨U, by simpa using hU, fun _ => hu⟩
  | succ n ih =>
    obtain ⟨U, hU, hu⟩ := ih
    let inc : ℕ × ℕ → ℕ × ℕ := fun a => (a.1 + 1, a.2 + 1)
    let W := insert (Dialogue.stop (0, 1)) (U.image (fun d => d.post inc))
    let k : Option (V × V) → Dialogue q (ℕ × ℕ)
      | none => .stop (0, 1)
      | some (_, v) => (count ask y n v).post inc
    have hw : W.card ≤ (1 + n * (Fintype.card V * B + 1)) + 1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans hU) 1)
    have hk : ∀ a, FitsPool F W (k a) := by
      rintro (_ | ⟨u, v⟩)
      · exact Finset.mem_insert_self _ _
      · exact ((hu v).post inc).mono (by
          intro d hd
          exact Finset.mem_insert_of_mem hd)
    obtain ⟨T, hT, ht⟩ := Dialogue.bind_family (fun x => h x y) hk
    refine ⟨T, hT.trans ?_, fun x => ?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [count]
      exact ht x

theorem count_size [Fintype V] {ask : V → V → Dialogue q (Option (V × V))}
    {B : ℕ} (h : ∀ x y, FitsSize F (ask x y) B) (y : V) (n : ℕ) (x : V) :
    FitsSize F (count ask y n x) (1 + n * (Fintype.card V * B + 1)) := by
  obtain ⟨U, hU, hu⟩ := count_pool h y n
  exact ⟨U, hU, hu x⟩

private theorem post_leavesIn {A C : Type} {S : Finset A} {T : Finset C}
    {t : Dialogue q A} (ht : LeavesIn S t) (g : A → C)
    (hg : ∀ a ∈ S, g a ∈ T) : LeavesIn T (t.post g) := by
  induction t with
  | stop a => exact hg a ht
  | ask i next ih => exact fun a => ih a (ht a)

/-- The two counters are bounded by the clock even off selected reply paths. -/
theorem count_leaves (ask : V → V → Dialogue q (Option (V × V)))
    (y : V) (n : ℕ) (x : V) :
    LeavesIn ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) (count ask y n x) := by
  induction n generalizing x with
  | zero => simp [count, LeavesIn]
  | succ n ih =>
    rw [count]
    apply Dialogue.leavesIn_bind
    rintro (_ | ⟨u, v⟩)
    · change (0, 1) ∈ (Finset.range (n + 1 + 1)) ×ˢ (Finset.range (n + 1 + 1))
      simp
    · refine post_leavesIn (ih v) _ ?_
      intro a ha
      simp only [Finset.mem_product, Finset.mem_range] at ha ⊢
      exact ⟨Nat.succ_lt_succ ha.1, Nat.succ_lt_succ ha.2⟩

end PathPrinting.Forest.Arbor
