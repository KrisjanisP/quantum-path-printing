module

public import PathPrinting.WriterRank
public import PathPrinting.NeighborDebit

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Paid

variable {V : Type} [LinearOrder V] {m R : ℕ} {ask : Node V}

/-- Every continuing tick consumes one pending command. A completed
nontrivial build pays at least one unit before creating new commands. -/
theorem Stream.ranked (hb : Stream.LeafBound ask m R)
    (hd : ∀ x y, Debits (ask {x} {y})) :
    Scribe.Ranked (Stream.step ask m) List.length (R+2) := by
  intro z v next i h
  cases z with
  | nil => simp [step,ret] at h
  | cons cmd rest =>
    cases cmd with
    | write u =>
      simp [step,ret] at h
      simp [h]
    | call n x y =>
      cases n with
      | zero =>
        simp [step,ret] at h
        simp [h]
      | succ n =>
        simp only [step,send] at h
        obtain ⟨⟨g,j⟩,hg,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        cases m with
        | zero =>
          obtain ⟨rfl,rfl⟩ : g = [] ∧ j = 0 := by simpa [build,ret] using hg
          simp [getCell] at he
          rw [← he.1.2,← he.2]
          simp
        | succ m =>
          have hj : 0 < j := by
            rw [build] at hg
            exact (hd x y).seq _ hg
          have hmul := Nat.le_mul_of_pos_right (R+2) hj
          cases hc : (getCell g x y).2 with
          | inl l =>
            have hl := hb x y g j hg l hc
            simp only [hc,Prod.mk.injEq,Sum.inr.injEq] at he
            rcases he with ⟨⟨_,rfl⟩,rfl⟩
            simp only [List.length_append,List.length_map,List.length_cons]
            omega
          | inr u =>
            simp only [hc,Prod.mk.injEq,Sum.inr.injEq] at he
            rcases he with ⟨⟨_,rfl⟩,rfl⟩
            simp only [List.length_cons]
            omega

variable [Fintype V] {c : V → ℕ} {r b A : ℕ} {α : ℝ}

def tickRate (b : ℕ) (α : ℝ) := baseRadius b α+2

theorem Settings.ranked (P : Settings) (G : SimpleGraph V) (B : Bank V c)
    (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A) (b : ℕ) (α : ℝ) :
    Scribe.Ranked (P.slotWriter B r G b A α) List.length (tickRate b α) :=
  Stream.ranked (nodeSlots_leafBound _ _ _ _ _ _ _)
    (fun _ _ => node_debits hc hr ha B b α _ _ _ (by simp) (by simp))

end PathPrinting.Balls
