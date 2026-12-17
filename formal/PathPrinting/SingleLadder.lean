module

public import PathPrinting.EdgeRegion
public import PathPrinting.Ladder
public import PathPrinting.DialoguePool

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Schedule
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def ladderScan (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (s : ℕ) : ℕ → Q.Scan n k Q.Scale
  | 0 => .stop (Fin.last (Q.b+1))
  | r+1 =>
    if h : s ≤ Q.b+1 then
      let j : Q.Scale := ⟨s, Nat.lt_succ_of_le h⟩
      if x = y then .stop j else
        .ask (.inl (some (f,.inl 2),.inr (i,.inr (j,false,x,y))))
          (fun v : ℝ => if 1/2 ≤ v then .stop j else ladderScan n k i f x y (s+1) r)
    else .stop (Fin.last (Q.b+1))

def climb (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V) :=
  Q.ladderScan n k i f x y 0 (Q.b+2)

theorem ladderScan_eval (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (s r : ℕ) (w : Q.Observations k × Q.Samples) :
    (Q.ladderScan n k i f x y s r).eval w =
      scanScale (Q.b+1) (fun j => Q.signal (Q.ladder w.1 f) i j false x y) s r := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    by_cases h : s ≤ Q.b+1
    · by_cases hxy : x = y
      · norm_num [ladderScan, scanScale, h, hxy, signal, Dialogue.eval]
      · simp only [ladderScan, scanScale, h, hxy, ↓reduceDIte, ↓reduceIte,
          Dialogue.eval, edgeMenu, signal, ladder, slice]
        split <;> simp_all [Dialogue.eval, signal, ladder, slice, not_le_of_gt]
        exact ih (s+1)
    · simp [ladderScan, scanScale, h, Dialogue.eval]

theorem climb_eval (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (w : Q.Observations k × Q.Samples) :
    (Q.climb n k i f x y).eval w = Q.scaleAt (Q.ladder w.1 f) i x y := by
  rw [climb, Q.ladderScan_eval, scanScale_eq]
  rfl

def ladderPart (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (s : ℕ) (a : Q.Address n k) : Prop :=
  ∃ j : Q.Scale, s ≤ j.val ∧
    a = .inl (some (f,.inl 2),.inr (i,.inr (j,false,x,y)))

theorem ladderScan_once (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (s r : ℕ) : (Q.ladderScan n k i f x y s r).Once (Q.ladderPart n k i f x y s) := by
  induction r generalizing s with
  | zero => trivial
  | succ r ih =>
    by_cases h : s ≤ Q.b+1
    · by_cases hxy : x = y
      · simp [ladderScan, h, hxy, Dialogue.Once]
      · simp only [ladderScan, h, hxy, ↓reduceDIte, ↓reduceIte, Dialogue.Once]
        refine ⟨⟨_, le_rfl, rfl⟩, ?_⟩
        intro v
        split
        · trivial
        · apply (ih (s+1)).mono
          intro a ⟨j, hj, ha⟩
          refine ⟨⟨j, by omega, ha⟩, ?_⟩
          intro he
          rw [he] at ha
          have : j.val = s := by
            have heq : j = ⟨s, Nat.lt_succ_of_le h⟩ := by
              injection ha with ha
              injection ha with _ ha
              injection ha with ha
              injection ha with _ ha
              injection ha with ha
              injection ha with ha _
              exact ha.symm
            exact congrArg Fin.val heq
          omega
    · simp [ladderScan, h, Dialogue.Once]

theorem ladderScan_work (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (s r : ℕ) (w : Q.Observations k × Q.Samples) :
    (Q.ladderScan n k i f x y s r).work w ≤ r*(n*Q.rate i) := by
  induction r generalizing s with
  | zero => simp [ladderScan, Dialogue.work]
  | succ r ih =>
    by_cases h : s ≤ Q.b+1
    · by_cases hxy : x = y
      · simp [ladderScan, h, hxy, Dialogue.work]
      · simp only [ladderScan, h, hxy, ↓reduceDIte, ↓reduceIte, Dialogue.work, edgeMenu]
        have hp : n * Q.testSteps (.inr (i,.inr (⟨s,Nat.lt_succ_of_le h⟩,false,x,y))) ≤
            n * Q.rate i := Nat.mul_le_mul_left n (le_max_right _ _)
        by_cases hv : (1:ℝ)/2 ≤ w.1 (some (f,.inl 2),.inr (i,.inr (⟨s,Nat.lt_succ_of_le h⟩,false,x,y)))
        · simp only [hv, ↓reduceIte, Dialogue.work]
          rw [Nat.succ_mul]
          omega
        · simp only [hv, ↓reduceIte]
          rw [Nat.succ_mul, Nat.add_comm]
          exact Nat.add_le_add (ih (s+1)) hp
    · simp [ladderScan, h, Dialogue.work]

theorem climb_block (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V) :
    (Q.climb n k i f x y).Block (Q.area n k (some (f,.inl 2)))
      ((Q.b+2)*(n*Q.rate i)) := by
  refine ⟨(Q.ladderScan_once n k i f x y 0 _).mono ?_, Q.ladderScan_work n k i f x y 0 _⟩
  rintro a ⟨j, _, rfl⟩
  rfl

theorem ladderScan_size (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (F : ∀ a, Finset ((Q.edgeMenu n k).Answer a)) (s r : ℕ) :
    FitsSize F (Q.ladderScan n k i f x y s r) (2*r+1) := by
  induction r generalizing s with
  | zero => simpa [ladderScan] using FitsSize.stop F (Fin.last (Q.b+1))
  | succ r ih =>
    by_cases h : s ≤ Q.b+1
    · by_cases hxy : x = y
      · obtain ⟨U, hc, hp⟩ := FitsSize.stop F (⟨s, Nat.lt_succ_of_le h⟩ : Q.Scale)
        refine ⟨U, by omega, ?_⟩
        simpa [ladderScan, h, hxy] using hp
      · obtain ⟨U, hc, hp⟩ := ih (s+1)
        let j : Q.Scale := ⟨s, Nat.lt_succ_of_le h⟩
        let t : Q.Scan n k Q.Scale := Q.ladderScan n k i f x y s (r+1)
        refine ⟨insert t (insert (.stop j) U), ?_, ?_⟩
        · have h1 := Finset.card_insert_le t (insert (.stop j) U)
          have h2 := Finset.card_insert_le (.stop j) U
          omega
        · change FitsPool F (insert t (insert (.stop j) U)) t
          simp only [t, ladderScan, h, hxy, ↓reduceDIte, ↓reduceIte, FitsPool]
          refine ⟨Finset.mem_insert_self _ _, ?_⟩
          intro v hv
          split
          · simp [FitsPool, j]
          · exact hp.mono (by intro a ha; simp [ha])
    · obtain ⟨U, hc, hp⟩ := FitsSize.stop F (Fin.last (Q.b+1))
      refine ⟨U, by omega, ?_⟩
      simpa [ladderScan, h] using hp

theorem climb_size (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (F : ∀ a, Finset ((Q.edgeMenu n k).Answer a)) :
    FitsSize F (Q.climb n k i f x y) (2*(Q.b+2)+1) :=
  Q.ladderScan_size n k i f x y F 0 _

end PathPrinting.Forest.Search
