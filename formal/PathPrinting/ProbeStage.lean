module

public import PathPrinting.FirstDialogue
public import PathPrinting.TerminalMenu
public import PathPrinting.ScanPool
public import PathPrinting.RankPool

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Dialogue Schedule
variable {I : Type} (J n : ℕ) (i : I) (accept : ℝ → Bool)

def calBit (j : Fin (J+1)) : Dialogue (menu I J n) Bool :=
  .get _ (i,j,false) (fun x : ℝ => decide (x ≤ 1/128))

def calibrateAt := through (calBit J n i) (List.finRange (J+1))

def readAt : Dialogue (menu I J n) Bool :=
  (calibrateAt J n i).bind fun o => match o with
    | none => .stop (accept 0)
    | some j => .get _ (i,j,true) accept

theorem cal_once : (calibrateAt J n i).Once
    (fun z : I × Index J => z.1 = i ∧ z.2.2 = false) := by
  have h := through_once (calBit J n i) (fun j (z : I × Index J) => z = (i,j,false))
    (fun _ => once_get rfl) (by rintro j k z rfl he; exact (Prod.mk.inj (Prod.mk.inj he).2).1)
    _ (List.nodup_finRange _)
  exact h.mono (by rintro z ⟨_,_,rfl⟩; exact ⟨rfl,rfl⟩)

theorem readAt_once : (readAt J n i accept).Once (fun z : I × Index J => z.1 = i) := by
  rw [readAt]
  apply (cal_once J n i).bind (T := fun z : I × Index J => z.1 = i ∧ z.2.2 = true)
  · rintro (_|j)
    · trivial
    · exact once_get ⟨rfl,rfl⟩
  · exact fun _ h => h.1
  · exact fun _ h => h.1
  · exact fun _ h g => Bool.false_ne_true (h.2.symm.trans g.2)

theorem bool_query {Ω : Type} {q : Menu Ω} (F : ∀ i, Finset (q.Answer i))
    (z : q.Index) (f : q.Answer z → Bool) : FitsSize F (.get q z f) 3 := by
  exact FitsSize.two (FitsSize.stop F false) (FitsSize.stop F true)
    (fun v => by cases f v <;> simp)

def probeSize (J : ℕ) := 1+(J+1)*(3+1)+(J+2)*3

theorem readAt_size (F : ∀ i, Finset ((menu I J n).Answer i)) :
    FitsSize F (readAt J n i accept) (probeSize J) := by
  have h := through_size (calBit J n i) (F := F) (N := 3)
    (fun _ => bool_query F _ _) (List.finRange (J+1))
  rw [List.length_finRange] at h
  rw [readAt,calibrateAt,probeSize,show J+2 = Fintype.card (Option (Fin (J+1))) by simp]
  apply h.finite_bind
  rintro (_|j)
  · exact (FitsSize.stop F _).mono (by decide)
  · exact bool_query F _ _

end PathPrinting.Forest.Terminal
