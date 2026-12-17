module

public import PathPrinting.LinearSpace
public import PathPrinting.SortBank

@[expose] public section
namespace PathPrinting.Electrical
open Ten Spool Board
open scoped GraphFlow

namespace Board.Slide
variable {E : Type} {b : ℕ} (ω : ℕ → Option E) (cmp : ℕ → ℕ → Bool)

def resume (v : File b) : Cursor b :=
  let p := restore v
  Nat.repeat (tick ω cmp) p.2.2.val p.1

def checkpoint (b k : ℕ) (back : Buffer b) :=
  dump (Nat.repeat (tick ω cmp) k (start b),back,
    ⟨steps b-k,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)

/-- Even in the middle of a shift, the finite file suffices to finish
the current sort, using the same read-only input and comparator. -/
theorem restart (b k : ℕ) (back : Buffer b) :
    resume ω cmp (checkpoint ω cmp b k back) = (0,run ω b cmp,none) := by
  obtain ⟨hv,hl⟩ := repeat_spec ω cmp (start b) k
  simp only [resume,checkpoint,restore_dump]
  rw [finish ω cmp _ (steps b-k) hl,hv]
  rfl

theorem steps_le (B N : ℕ) (hn : 1 ≤ N) : steps (B*N) ≤ B*(B+2)*N^2 := by
  calc
    _ ≤ B*N*((B+2)*N) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul]; omega)
    _ = _ := by ring

end Board.Slide

noncomputable def sortFactor (R : Rules) := boundaryFactor R + 66322 + (14*R.batches+112)

/-- Register, schedule and resumption guarantees for either ranking pass.
The comparator and the input table are external to the sort cursor. -/
def Sorting (R : Rules) (n : ℕ) :=
  let b := R.batches*size n
  Slide.steps b ≤ R.batches*(R.batches+2)*size n^2 ∧
  ∀ (E : Type) (ω : ℕ → Option E) (cmp : ℕ → ℕ → Bool),
    Slide.Holds cmp (Slide.clocked ω b cmp) (indices ω b) ∧
    ∀ k back, Slide.resume ω cmp (Slide.checkpoint ω cmp b k back) =
      (0,Slide.clocked ω b cmp,none)

theorem sorting (R : Rules) (n : ℕ) : Sorting R n := by
  refine ⟨Slide.steps_le _ _ (Nat.one_le_pow _ _ (by decide)),fun E ω cmp =>
    ⟨Slide.clocked_spec _ _ _,fun k back => ?_⟩⟩
  rw [Slide.clocked_eq,Slide.restart]

variable {V I : Type} [Fintype V] [Fintype I] {R : Rules} {g n : ℕ} {β α : ℝ}

/-- Keep a paused sorter, including its second buffer, together with all
the named tables, test bank, timer and writer snapshots. -/
theorem Ten.Public.sort_space (h : Public R g n β α) (hn : Fintype.card V = n)
    (hi : Fintype.card I ≤ 2^size n) (D : SimpleGraph V) {K : ℕ}
    (hk : K ≤ (driver R g n).A.b.K) :
    Fintype.card (Suspended V I R g n) * Fintype.card (Tables D I R g n K) * testStates n *
      Fintype.card (Slide.File (R.batches*size n)) ≤ 2^(sortFactor R * size n ^ 2) := by
  rw [sortFactor,Nat.add_mul,pow_add]
  exact Nat.mul_le_mul (h.named_space hn hi D hk)
    (Slide.file_joint h.batch_bound (Nat.one_le_pow _ _ (by decide)))

end PathPrinting.Electrical
