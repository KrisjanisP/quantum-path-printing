module

public import PathPrinting.ArborCutSkip
public import PathPrinting.ArborDeck

@[expose] public section
namespace PathPrinting.Physical.PinPhase
open Blocks.Triad Forest.Screen

/-- Compare with the full bus address of auxiliary slot zero for each present pin. -/
def labels {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ) (pins : Fin 2 → Option (Fin n)) :
    Fin 2 → Option (Fin (2^(u+1+(p+q)))) :=
  fun i => (pins i).map (fun v => indexBits _ (bus (indexLabel h) p q (v,.inr 0)))

theorem labels_eq {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ) (pins : Fin 2 → Option (Fin n))
    (x : Word (u+1+(p+q))) :
    busPin h p q pins x = decide (∃ i : Fin 2, some (indexBits _ x) = labels h p q pins i) := by
  have hl (i : Fin 2) : some (indexBits _ x) = labels h p q pins i ↔
      ∃ v, pins i = some v ∧ parseBus h p q x = some (v,.inr 0) := by
    cases hi : pins i with
    | none => simp [labels,hi]
    | some v =>
      simp only [labels,hi,Option.map_some,Option.some.injEq,Equiv.apply_eq_iff_eq,
        exists_eq_left']
      constructor
      · rintro rfl
        exact parseBus_bus h p q _
      · intro hp
        exact (parseBus_some h p q _ _ hp).symm
  simp only [hl]
  cases hx : parseBus h p q x with
  | none => simp [busPin,hx]
  | some a =>
    rcases a with ⟨v,j⟩
    cases j with
    | inl j => simp [busPin,hx]
    | inr j =>
      by_cases hj : j = 0
      · subst j
        simp [busPin,hx]
      · simp [busPin,hx,hj]

variable {d : ℕ}

abbrev Bank (d : ℕ) := Fin 2 → SkipStore d
abbrev Gate (d : ℕ) := Fin 2 × Skip d

def Gate.act (x : Word d) (g : Gate d) (z : Bank d) : Bank d :=
  Function.update z g.1 (g.2.act (indexBits d x) (z g.1))

theorem Gate.inv (x : Word d) (g : Gate d) : Function.Involutive (Gate.act x g) := by
  intro z
  simp only [Gate.act,Function.update_self,Function.update_idem,
    Skip.inv (indexBits d x) g.2 (z g.1),Function.update_eq_self]

def fresh (d : ℕ) : Bank d := fun _ => freshSkip d

def program (s : Fin 2 → Option (Fin (2^d))) : List (Gate d) :=
  (skip (s 0)).map (fun g => (0,g)) ++ (skip (s 1)).map (fun g => (1,g))

private theorem sweep_part (x : Word d) (i : Fin 2) (c : List (Skip d)) (z : Bank d) :
    Blocks.Triad.sweep Gate.act x (c.map (fun g => (i,g))) z =
      Function.update z i (Blocks.Triad.sweep Skip.act (indexBits d x) c (z i)) := by
  have h := sweep_map Gate.act x (fun g => (i,g)) (Skip.act (indexBits d x))
    (Function.update z i) (fun g w => by simp [Gate.act]) c (z i)
  simpa only [Blocks.Triad.sweep,Function.update_eq_self] using h

theorem program_run (s : Fin 2 → Option (Fin (2^d))) (x : Word d) :
    let z := Blocks.Triad.sweep Gate.act x (program s) (fresh d)
    (!different (z 0) || !different (z 1)) = decide (∃ i : Fin 2, some (indexBits d x) = s i) := by
  dsimp only
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [program,sweep_append,sweep_part,Function.update_self,Function.update_of_ne h01,
    Function.update_of_ne h10,fresh,skip_run,Fin.exists_fin_two,← decide_not,ne_eq,not_not,
    Bool.decide_or]

theorem program_busPin {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ) (pins : Fin 2 → Option (Fin n))
    (x : Word (u+1+(p+q))) :
    let z := Blocks.Triad.sweep Gate.act x (program (labels h p q pins)) (fresh _)
    (!different (z 0) || !different (z 1)) = busPin h p q pins x := by
  rw [labels_eq]
  exact program_run _ _

theorem program_length (s : Fin 2 → Option (Fin (2^d))) :
    (program s).length ≤ 4*(2*(d+1)+1) := by
  simp only [program,List.length_append,List.length_map]
  have h₀ := skip_length (s 0)
  have h₁ := skip_length (s 1)
  omega

theorem card_bank (d : ℕ) : Fintype.card (Bank d) = 2^(4*(d+3)) := by
  simp only [Bank,Fintype.card_fun,Fintype.card_fin,card_skip,← pow_mul]
  congr 1
  omega

end PathPrinting.Physical.PinPhase
