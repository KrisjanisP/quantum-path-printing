module

public import PathPrinting.BallDemand
public import PathPrinting.NeighborSurvey

@[expose] public section
noncomputable section
namespace PathPrinting.Builds
open Balls

variable {P : Pricing} {V : Type}

theorem collect {X : Type} {n : ℕ} {p : Fin n → Paid X}
    (h : ∀ i, Builds P (p i)) : Builds P (Paid.collect n p) := by
  induction n with
  | zero => exact ret P _
  | succ n ih =>
    rw [Paid.collect]
    exact (h 0).seq (fun a => (ih (fun i => h i.succ)).send _)

variable [Fintype V] [LinearOrder V] {c : V → ℕ} {B : Bank V c} {r : ℕ}

omit [Fintype V] in
theorem watch (h : ∀ v f, Builds P (locate B r v f))
    (A : ℕ) (J : ℝ) (z : V) (d : ℕ) :
    Builds P (Balls.watch B r A J z d) :=
  scan h A _ z d

omit [Fintype V] in
theorem screen (G : SimpleGraph V) {probe : Probe V}
    (hp : ∀ D, (D = G ∨ ∃ Z, D = eraseSet G Z) → ∀ x y, Builds P (probe D x y))
    (x y z : V) (γ : ℝ) (outer inner : Option (Finset V)) :
    Builds P (Balls.screen G x y z γ probe outer inner) := by
  classical
  cases outer with
  | none => exact ret P _
  | some S =>
    simp only [Balls.screen]
    split
    · exact ret P _
    · apply (hp G (Or.inl rfl) x z).seq
      intro a
      apply (hp G (Or.inl rfl) y z).seq
      intro d
      split
      · exact (hp _ (Or.inr ⟨_, rfl⟩) x y).send _
      · exact ret P _

omit [Fintype V] in
theorem examineSlots (h : ∀ v f, Builds P (locate B r v f))
    (G : SimpleGraph V) {probe : Probe V}
    (hp : ∀ D, (D = G ∨ ∃ Z, D = eraseSet G Z) → ∀ x y, Builds P (probe D x y))
    (x y : V) (b A : ℕ) (γ J : ℝ)
    (endpoint : G.edgeSet → V) (o : Option G.edgeSet) :
    Builds P (Balls.examineSlots B r G x y b A γ J endpoint probe o) := by
  cases o with
  | none => exact ret P _
  | some e =>
    rw [Balls.examineSlots]
    exact (watch h A J _ _).seq (fun a =>
      (watch h A J _ _).seq (fun u => screen G hp x y _ γ a u))

omit [Fintype V] in
theorem pickSlots (h : ∀ v f, Builds P (locate B r v f))
    {n : ℕ} (G : SimpleGraph V) (x : V) (b A : ℕ) (γ J : ℝ)
    (d : Fin n → Option G.edgeSet) (u : Fin n → Check V) :
    Builds P (Balls.pickSlots B r G x b A γ J d u) := by
  classical
  unfold Balls.pickSlots
  dsimp only
  split
  · exact (watch h A J _ _).send _
  · exact ret P _

omit [Fintype V] in
theorem surveySlots (h : ∀ v f, Builds P (locate B r v f))
    (G : SimpleGraph V) {probe : Probe V}
    (hp : ∀ D, (D = G ∨ ∃ Z, D = eraseSet G Z) → ∀ x y, Builds P (probe D x y))
    {n : ℕ} (x y : V) (b A : ℕ) (γ J : ℝ)
    (endpoint : G.edgeSet → V) {draws : Paid (Fin n → Option G.edgeSet)}
    (hd : Builds P draws) :
    Builds P (Balls.surveySlots B r G x y b A γ J endpoint probe draws) := by
  unfold Balls.surveySlots
  exact hd.seq (fun d => (collect (fun i => examineSlots h G hp x y b A γ J endpoint (d i))).seq
    (fun u => pickSlots h G x b A γ J d u))

end PathPrinting.Builds
