module

public import PathPrinting.PrintCode

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Script
variable {V I : Type}

theorem Fits.mono {p : Script V I} {m n : ℕ} (h : p.Fits m) (hm : m ≤ n) :
    p.Fits n := by
  induction p generalizing m n with
  | halt b => simp only [Fits] at *; omega
  | put a p ih =>
    simp only [Fits] at h ⊢
    exact ⟨by omega, ih h.2 (by omega)⟩
  | ask law f ih =>
    simp only [Fits] at h ⊢
    exact ⟨by omega, fun z => ih z (h.2 z) (by omega)⟩

theorem Fits.pipe {p q : Script V I} {m n : ℕ} (h : p.Fits m) (hq : q.Fits n) :
    (p.pipe q).Fits (m+n) := by
  induction p generalizing m n with
  | halt b =>
    cases b
    · simp [Script.pipe, Fits] at h ⊢
      omega
    · simp only [Script.pipe, ↓reduceIte]
      exact hq.mono (by omega)
  | put a p ih =>
    simp only [Script.pipe, Fits] at h ⊢
    refine ⟨by omega, ?_⟩
    exact (ih h.2 hq).mono (by omega)
  | ask law f ih =>
    simp only [Script.pipe, Fits] at h ⊢
    refine ⟨by omega, fun z => ?_⟩
    exact (ih z (h.2 z) hq).mono (by omega)

def fuel : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*fuel k + 2

theorem fuel_pos (k : ℕ) : 1 ≤ fuel k := by
  cases k <;> simp [fuel]

theorem Fits.node {p q : Script V I} {k : ℕ} (hp : p.Fits (fuel k))
    (hq : q.Fits (fuel k)) (a : Arrow V I) :
    (p.pipe (.put a q)).Fits (fuel (k+1)-1) := by
  have hput : (Script.put a q).Fits (fuel k + 1) := by
    simp only [Fits]
    exact ⟨by omega, by simpa using hq⟩
  have h := hp.pipe hput
  apply h.mono
  simp only [fuel]
  omega

theorem fuel_eq (k : ℕ) : fuel k + 2 = 3*2^k := by
  induction k with
  | zero => simp [fuel]
  | succ k ih =>
    simp only [fuel, pow_succ]
    omega

end PathPrinting.Electrical.Script
