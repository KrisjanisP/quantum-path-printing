module

public import PathPrinting.Gap
public import PathPrinting.Padding
public import PathPrinting.RootLimit

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open Hash MeasureTheory ProbabilityTheory

abbrev Coins (u stride L : ℕ) := Tape (Torus u) Coin stride L

variable {u r z stride L : ℕ} (e : Torus u ≃ Seed r × Bits z)

def seeds (w : Coins u stride L) (j : Fin L) : Seed r :=
  (e (visit (replay (command u) stride) w.1 w.2 j)).1

def fails (w : Coins u stride L) (B : Finset (Seed r)) : Finset (Fin L) :=
  Finset.univ.filter fun j => seeds e w j ∈ B

lemma fails_eq (w : Coins u stride L) (B : Finset (Seed r)) :
    fails e w B = badPositions (replay (command u) stride) (pull (fun a => (e a).1) B) w := by
  classical
  ext i
  rw [mem_badPositions,mem_pull,fails,Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

variable [MeasurableSpace (Coins u stride L)] [MeasurableSingletonClass (Coins u stride L)]

theorem any_seed (B : Finset (Seed r)) :
    (uniformOn (Set.univ : Set (Coins u stride L))).real
      {w | ∃ j, seeds e w j ∈ B} ≤ (L:ℝ) * density B := by
  simpa only [seeds,mem_pull,density_pull] using
    any_visit (stride := stride) (L := L) (command u) rate rate_range.1 rate_range.2.le
      (mixes u) (pull (fun a => (e a).1) B)

theorem seed_hits (B : Finset (Seed r)) (s : Finset (Fin L)) (hs : 0 < s.card) :
    (uniformOn (Set.univ : Set (Coins u stride L))).real {w | s ⊆ fails e w B} ≤
      density B * (density B + (1-density B)*rate^stride)^(s.card-1) := by
  simp only [fails_eq]
  simpa only [density_pull] using
    spaced_bound (stride := stride) (command u) rate rate_range.1 rate_range.2.le
      (mixes u) (pull (fun a => (e a).1) B) s hs

theorem seed_majorities {A : Type} [Fintype A] (hL : 0 < L)
    (ε : ℝ) (hmix : rate^stride ≤ ε)
    (B : A → Finset (Seed r)) (hb : ∀ a, density (B a) ≤ ε) :
    (uniformOn (Set.univ : Set (Coins u stride L))).real
      {w | ∃ a, L ≤ 2*(fails e w (B a)).card} ≤
      Fintype.card A * ((2:ℝ)^L * (2*ε)^((L+1)/2-1)) := by
  simp only [fails_eq]
  exact many_bad (command u) hL rate rate_range.1 rate_range.2.le (mixes u) ε hmix
    (fun a => pull (fun x => (e x).1) (B a)) (fun a => by rw [density_pull]; exact hb a)

end PathPrinting.SeedWalk
