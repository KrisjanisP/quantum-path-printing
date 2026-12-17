module

public import PathPrinting.TableEnvelope
public import PathPrinting.TableSupport

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

/-- Width of both stacks together, measured between writer cycles.
The timer, remaining fuel and temporary node workspace are separate. -/
def stackBits (b A : ℕ) (α : ℝ) (N : ℕ) :=
  Table.workWidth A (baseRadius b α) (depthFactor A α) 1 * widthLog N^2

variable {P : Settings} {A b : ℕ} {α δ : ℝ}

set_option synthInstance.maxSize 4096 in
theorem Settings.Sized.stacks {V : Type} [Fintype V]
    (hs : P.Sized b A α (Fintype.card V) δ) (hn : 1 ≤ Fintype.card V)
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) :
    let N := Fintype.card V
    Fintype.card (Table.Work V A (baseRadius b α) (P.heightCap N)) ≤ 2^stackBits b A α N := by
  intro N
  have hv : Fintype.card V ≤ 2^widthLog N :=
    (Nat.le_succ N).trans (Nat.le_pow_clog (by decide : 1 < 2) (N+1))
  have hu : 1 ≤ widthLog N := by exact_mod_cast (widthLog_bound hn).1
  have hm := Settings.depth_log hb hA ha ha' hs.dyadic N
  exact (Table.work_card hv _ _ _).trans
    (Nat.pow_le_pow_right (by decide) (Table.work_square _ _ hu hm))

end PathPrinting.Balls
