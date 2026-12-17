module

public import PathPrinting.NeighborLayer
public import PathPrinting.NeighborPort

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid

variable {V : Type} [LinearOrder V] {A R : ℕ} {fits : V → Prop} {x : V}

open Classical in
/-- Check every capacity on the current frontier before requesting
any of its neighbors. The last layer costs no further searches. -/
def boundedExplore (ask : Fresh V) (A : ℕ) (fits : V → Prop) (x : V) :
    ℕ → Paid (Option (Finset V))
  | 0 => ret (if 1 ≤ A then some {x} else none)
  | k+1 => (boundedExplore ask A fits x k).seq fun s => match s with
    | none => ret none
    | some S => if ∀ v ∈ S, fits v then layer ask A S else ret none

def searches (A R : ℕ) : ℝ := R*((A:ℝ)*(A+1))

theorem searches_nonneg (A R : ℕ) : 0 ≤ searches A R := by
  unfold searches
  positivity

theorem boundedExplore_card (ask : Fresh V) {S : Finset V} {u : ℕ}
    (h : (some S,u) ∈ (boundedExplore ask A fits x R).support) : S.card ≤ A := by
  classical
  cases R with
  | zero =>
    simp only [boundedExplore] at h
    split at h
    · rename_i hA
      obtain ⟨rfl,_⟩ := (show S = {x} ∧ u = 0 by simpa [ret] using h)
      simpa using hA
    · simp [ret] at h
  | succ k =>
    rw [boundedExplore] at h
    obtain ⟨⟨a,i⟩,_,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨⟨b,j⟩,hb,he⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    have he' : b = some S := congrArg Prod.fst he
    subst b
    cases a with
    | none => simp [ret] at hb
    | some U =>
      dsimp only at hb
      split at hb
      · exact layer_card hb
      · simp [ret] at hb

variable [Fintype V] {G : SimpleGraph V} {ask : Fresh V} {δ T L : ℝ}
  {c : V → ℕ} {B : Bank V c}

/-- The replies need their stated law only on vertices reachable by
correct earlier expansions. Overflow and rejection count as exact
answers when the corresponding deterministic search rejects. -/
theorem boundedExplore_spec (ht : 0 ≤ T) (hd : 0 ≤ δ)
    (ha : ∀ v, near G x R v → fits v → ∀ U, Meets (ask v U) (Found G v U) T δ) :
    Meets (boundedExplore ask A fits x R) (fun q => q = explore G A fits x R)
      (searches A R*T) (searches A R*δ) := by
  classical
  induction R with
  | zero =>
    simp only [boundedExplore,explore,searches,Nat.cast_zero,zero_mul]
    exact ret_meets rfl le_rfl le_rfl
  | succ k ih =>
    have hs : searches A (k+1) = searches A k + (A:ℝ)*(A+1) := by
      simp [searches,add_mul]
    rw [boundedExplore,hs,add_mul,add_mul]
    apply (ih (fun v hv => ha v (hv.mono (by omega)))).seq (by positivity)
    rintro q rfl
    simp only [explore]
    cases he : explore G A fits x k with
    | none => exact ret_meets rfl (by positivity) (by positivity)
    | some S =>
      obtain ⟨hS,hc⟩ := explore_spec G A fits x k S he
      dsimp only
      by_cases hf : ∀ v ∈ S, fits v
      · rw [ite_eq_left hf]
        simp only [and_iff_right hf]
        refine layer_spec (G := G) (ask := ask) ht hd hc ?_
        intro v hv
        have hn := (mem_vertices G x k v).mp (hS ▸ hv)
        exact ha v (hn.mono (by omega)) (hf _ hv)
      · rw [ite_eq_right hf]
        simp only [ite_eq_right (not_and_of_not_left _ hf)]
        exact ret_meets rfl (by positivity) (by positivity)

def scan (B : Bank V c) (r A : ℕ) (fits : V → Prop) (x : V) (R : ℕ) :=
  boundedExplore (fresh B r) A fits x R

theorem CoversGraph.scan_spec (h : CoversGraph B G) (r A : ℕ)
    (hc : ∀ v, near G x R v → fits v → (c v:ℝ) ≤ L) :
    Meets (scan B r A fits x R) (fun q => q = explore G A fits x R)
      (searches A R * (10*r*Real.sqrt L)) (searches A R * (3/4:ℝ)^r) := by
  apply boundedExplore_spec (by positivity) (by positivity)
  intro v hv hf U
  exact (h.fresh_spec r v U).weaken (fun _ q => q)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hc v hv hf)) (by positivity)) le_rfl

end PathPrinting.Balls
