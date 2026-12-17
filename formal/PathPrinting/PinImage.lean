module

public import PathPrinting.PinSearch

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots Ripple

variable {A E D : Type} [Fintype A] [Fintype E] [Fintype D] {d : ℕ}

def Prepared (e : Idx A E D ↪ Word d) (α : ℝ) (s : A → ℝ) :=
  ∃ P : PinProgram d, P.price ≤ d+3 ∧
    P.run = inject (parked e) (fun i => start E D α s i)

omit [Fintype A] in
theorem start_inject (e : Idx A E D ↪ Word d) (α : ℝ) (s : A → ℝ) :
    inject (parked e) (fun i => start E D α s i) =
      inject (parked (Function.Embedding.inl.trans e)) (fun a => α * s a) := by
  have he : (fun i => start E D α s i) =
      inject (Function.Embedding.inl : A ↪ Idx A E D) (fun a => α * s a) := by
    funext i
    cases i with
    | inl a => exact (inject_apply Function.Embedding.inl (fun j => α * s j) a).symm
    | inr j =>
      rw [inject_outside]
      · rfl
      · rintro ⟨i,h⟩
        exact Sum.inl_ne_inr h
  rw [he,inject_trans]
  rfl

theorem prepare_one (e : Idx Unit E D ↪ Word d) :
    Prepared e 1 (fun _ => 1) := by
  let a := (Function.Embedding.inl : Unit ↪ Idx Unit E D).trans e
  refine ⟨.single (a ()),PinProgram.bound _,?_⟩
  rw [start_inject]
  simpa only [one_mul] using PinProgram.single_eq a

theorem prepare_two (e : Idx Bool E D ↪ Word d) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Prepared e scale (signs s) := by
  let a := (Function.Embedding.inl : Bool ↪ Idx Bool E D).trans e
  have hn : ∃ n : Bool, s = signOf n := by
    rcases hs with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨n,rfl⟩ := hn
  refine ⟨scanPair a n,PinProgram.bound _,?_⟩
  rw [start_inject]
  exact scanPair_run a n

end PathPrinting.Physical
