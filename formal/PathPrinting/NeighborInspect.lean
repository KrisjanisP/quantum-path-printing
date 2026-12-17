module

public import PathPrinting.NeighborBall
public import PathPrinting.BallPair

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Paid
open scoped GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t x y z : V}
  {p : G.Walk s t} {b A i j : ℕ} {α γ H J ε T ρ : ℝ} {c : V → ℕ}
  {B : Bank V c} {probe : Probe V} {endpoint : G.edgeSet → V}

theorem explore_prefix {fits : V → Prop} {a d : ℕ} {S : Finset V}
    (h : explore G A fits z d = some S) (hle : a ≤ d) :
    explore G A fits z a = some (vertices G z a) := by
  induction d generalizing S with
  | zero =>
    obtain rfl : a = 0 := by omega
    rw [h,(explore_spec _ _ _ _ _ _ h).1]
  | succ d ih =>
    rcases Nat.eq_or_lt_of_le hle with he | hl
    · subst a
      rw [h,(explore_spec _ _ _ _ _ _ h).1]
    rw [explore] at h
    split at h
    · contradiction
    · rename_i U hu
      exact ih hu (Nat.le_of_lt_succ hl)

/-- The installed deletion is specified by the stored list, not by a
distance predicate evaluated by the probe. -/
def eraseSet (G : SimpleGraph V) (Z : Finset V) :=
  G.deleteEdges (Subtype.val '' {e : G.edgeSet | ∃ v ∈ e.val, v ∈ Z})

theorem eraseSet_vertices (G : SimpleGraph V) (z : V) (d : ℕ) :
    eraseSet G (vertices G z d) = remove G z d := by
  unfold eraseSet remove
  congr 2
  ext e
  simp [mem_incident,mem_vertices]

def screen (G : SimpleGraph V) (x y z : V) (γ : ℝ) (probe : Probe V)
    (outer inner : Option (Finset V)) : Paid (Check V) := by
  classical
  exact match outer with
    | none => ret (emptyCheck z)
    | some S =>
      if x ∈ S ∨ y ∈ S then ret (emptyCheck z) else
      (probe G x z).seq fun a =>
      (probe G y z).seq fun d =>
        let q : Check V := ⟨z,true,a,d,0⟩
        if q.keep γ then
          (probe (eraseSet G (inner.getD ∅)) x y).send fun score => {q with score := score}
        else ret q

theorem screen_eq (G : SimpleGraph V) (x y z : V) (b A : ℕ) (γ J : ℝ)
    (c : V → ℝ) (probe : Probe V) :
    screen G x y z γ probe (explore G A (fun v => c v ≤ J^2) z (4*boundaryRadius b))
      (explore G A (fun v => c v ≤ J^2) z (coreRadius b)) =
      inspect G x y z b A γ J c probe := by
  classical
  unfold screen inspect
  cases he : explore G A (fun v => c v ≤ J^2) z (4*boundaryRadius b) with
  | none => rfl
  | some S =>
    have hle : coreRadius b ≤ 4*boundaryRadius b := by unfold coreRadius boundaryRadius; omega
    rw [explore_prefix he hle]
    simp only [Option.getD_some,eraseSet_vertices,emptyCheck]

variable [LinearOrder V]

def watch (B : Bank V c) (r A : ℕ) (J : ℝ) (z : V) (d : ℕ) :=
  scan B r A (fun v => weight c v ≤ J^2) z d

theorem CoversGraph.watch_spec (h : CoversGraph B G) (r A : ℕ) (z : V) (d : ℕ)
    (hJ : 0 ≤ J) (hT : J ≤ T) :
    Meets (watch B r A J z d) (fun q => q = explore G A (fun v => weight c v ≤ J^2) z d)
      (searches A d*(10*r*T)) (searches A d*(3/4:ℝ)^r) := by
  have hs := h.scan_spec (x := z) (R := d) (fits := fun v => weight c v ≤ J^2)
    (L := J^2) r A (fun _ _ h => h)
  rw [Real.sqrt_sq hJ] at hs
  exact hs.weaken (fun _ h => h) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hT (by positivity)) (searches_nonneg _ _)) le_rfl

def examineSlots (B : Bank V c) (r : ℕ) (G : SimpleGraph V) (x y : V)
    (b A : ℕ) (γ J : ℝ) (endpoint : G.edgeSet → V) (probe : Probe V) :
    Option G.edgeSet → Paid (Check V)
  | none => ret (emptyCheck x)
  | some e =>
    let z := endpoint e
    (watch B r A J z (4*boundaryRadius b)).seq fun a =>
    (watch B r A J z (coreRadius b)).seq fun u => screen G x y z γ probe a u

def checkCalls (b A : ℕ) := searches A (4*boundaryRadius b) + searches A (coreRadius b)

theorem Window.examineSlots (W : Window p b A α i j x y)
    (S : Scale γ ((j-i : ℕ):ℝ) H) (h : CoversGraph B G) (r : ℕ)
    (hend : ∀ e, endpoint e ∈ e.val) (hp : Probed probe G x H ε T ρ)
    (hJ : 0 ≤ J) (hT : J ≤ T) (hr : 0 ≤ ρ) (o : Option G.edgeSet) :
    Meets (Balls.examineSlots B r G x y b A γ J endpoint probe o)
      (fun q => ∀ e, o = some e → q.Sound G x y b A γ H J ε (weight c) e)
      (checkCalls b A * (10*r*T) + 3*T) (checkCalls b A * (3/4:ℝ)^r + 3*ρ) := by
  have ht := hJ.trans hT
  have hn := searches_nonneg A (coreRadius b)
  have hm := searches_nonneg A (4*boundaryRadius b)
  have he := W.examine (b := b) (A := A) (J := J) (c := weight c) S hend hp ht hr o
  cases o with
  | none =>
    exact he.weaken (fun _ q => q) (le_add_of_nonneg_left (by unfold checkCalls; positivity))
      (le_add_of_nonneg_left (by unfold checkCalls; positivity))
  | some e =>
    rw [Balls.examineSlots,checkCalls,add_mul,add_mul,add_assoc,add_assoc _ _ (3*ρ)]
    apply (h.watch_spec r A _ _ hJ hT).seq (by positivity)
    rintro a rfl
    apply (h.watch_spec r A _ _ hJ hT).seq (by positivity)
    rintro u rfl
    rw [screen_eq]
    exact he

end PathPrinting.Balls
