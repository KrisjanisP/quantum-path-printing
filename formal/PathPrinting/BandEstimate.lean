module

public import PathPrinting.BatchScale
public import PathPrinting.BandFlow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

def decodeR (H a : ℝ) := H * (1 / (min 1 (max (1/2) a)) - 1)

def decodeZ (H a b c : ℝ) :=
  (decodeR H a + decodeR H b - decodeR H c) / 2

theorem decodeR_error {H R a ε : ℝ} (hH : 0 < H) (hR : 0 ≤ R)
    (hRH : R ≤ H) (ha : |a - H/(H+R)| ≤ ε) :
    |decodeR H a - R| ≤ 4*H*ε := by
  have h := mul_le_mul_of_nonneg_left (inverse_ratio hH hR hRH ha) hH.le
  have heq : H * (1 / min 1 (max (1 / 2) a) - 1 - R / H) =
      decodeR H a - R := by
    unfold decodeR
    field_simp
  have h' : |H * (1 / min 1 (max (1 / 2) a) - 1 - R / H)| ≤ H * (4 * ε) := by
    simpa [abs_mul, abs_of_pos hH] using h
  rw [heq] at h'
  nlinarith

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y v : V}
  {N : Net V G.edgeSet} {F A B : G.edgeSet → ℝ} {f : V → ℝ}

theorem decodeZ_error {H a b c ε : ℝ} (hH : 0 < H)
    (hF : Electric N x y F) (hf : F = grad N f)
    (hA : Electric N x v A) (hB : Electric N y v B)
    (hFH : energy F ≤ H) (hAH : energy A ≤ H) (hBH : energy B ≤ H)
    (ha : |a - H/(H+energy F)| ≤ ε)
    (hb : |b - H/(H+energy A)| ≤ ε)
    (hc : |c - H/(H+energy B)| ≤ ε) :
    |decodeZ H a b c - (f x-f v)| ≤ 6*H*ε := by
  have h1 := abs_le.mp (decodeR_error hH (energy_nonneg F) hFH ha)
  have h2 := abs_le.mp (decodeR_error hH (energy_nonneg A) hAH hb)
  have h3 := abs_le.mp (decodeR_error hH (energy_nonneg B) hBH hc)
  have hz := electric_coordinate hF hf hA hB
  apply abs_le.mpr
  unfold decodeZ
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem decodeZ_path {p : G.Walk x y} {k : ℕ} {H : ℝ}
    (hH : 0 < H) (hor : IsOrientation G N)
    (hp : p.length = G.dist x y) (hk : k ≤ p.length)
    (hPH : (p.length : ℝ) ≤ H) (hF : Electric N x y F)
    (hf : F = grad N f) (hFH : energy F ≤ H) :
    ∃ A B : G.edgeSet → ℝ,
      Electric N x (p.getVert k) A ∧ Electric N y (p.getVert k) B ∧
      energy A ≤ H ∧ energy B ≤ H ∧
      ∀ a b c ε : ℝ,
        |a - H/(H+energy F)| ≤ ε →
        |b - H/(H+energy A)| ≤ ε →
        |c - H/(H+energy B)| ≤ ε →
        |decodeZ H a b c - (f x-f (p.getVert k))| ≤ 6*H*ε := by
  obtain ⟨q, hq, hql⟩ := segment_exists p (show 0 ≤ k by omega) hk
  obtain ⟨r, hr, hrl⟩ := segment_exists p hk (show p.length ≤ p.length by rfl)
  have hqp := Walk.isPath_of_isSubwalk hq (p.isPath_of_length_eq_dist hp)
  have hrp := Walk.isPath_of_isSubwalk hr (p.isPath_of_length_eq_dist hp)
  obtain ⟨A,hA,hAE⟩ := exists_electric_le_path G N hor q hqp
  obtain ⟨B,hB,hBE⟩ := exists_electric_le_path G N hor r.reverse hrp.reverse
  have hAH : energy A ≤ H := by
    have hlen : q.length ≤ p.length := by simpa [hql] using hk
    exact hAE.trans ((Nat.cast_le.mpr hlen).trans hPH)
  have hBH : energy B ≤ H := by
    have hlen : r.reverse.length ≤ p.length := by simp [hrl]
    exact hBE.trans ((Nat.cast_le.mpr hlen).trans hPH)
  have hA' : Electric N x (p.getVert k) A := by simpa using hA
  have hB' : Electric N y (p.getVert k) B := by simpa using hB
  exact ⟨A,B,hA',hB',hAH,hBH,fun a b c ε ha hb hc =>
    decodeZ_error hH hF hf hA' hB' hFH hAH hBH ha hb hc⟩

end PathPrinting.Electrical
