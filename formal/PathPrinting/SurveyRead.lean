module

public import PathPrinting.EndScheduled
public import PathPrinting.BandMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Forest

structure Reading where
  H : ℕ
  hat : ℝ
  z : ℝ

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u a b : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {L : ℕ} {T : ℝ}

namespace Dial
variable (C : Dial V)

/-- A guard is read once per pair. Its two estimates are shared by
the loop decision, optional-jump decision and steering test. -/
def survey (D : SimpleGraph V) (u : V) (s : V × V) : PMF Reading :=
  (C.height D s).bind fun H =>
  ((ratio C.P C.c H C.i D s.1 s.2).map Prod.fst).bind fun r =>
  ((coordinate C.P C.c H C.i D s.1 s.2 u).map Prod.fst).map fun z =>
    ⟨H,decodeR H r,z⟩

def readRisk := C.heightRisk + (C.P.η+3*C.P.η)
def drawErr := 4*Real.sqrt C.P.θ + C.P.θ/8
def err := C.drawErr + 3*C.P.η
def tolerance (H : ℕ) := 6*H*(5*C.P.θ)

/-- The index j is external to the experiment. Taking j = length
gives a certificate without any accuracy assumption on the tail. -/
structure Seen (l : D.Walk a b) (R : Rules) (L : ℕ) (u : V) (j : ℕ) (r : Reading) where
  F : D.edgeSet → ℝ
  f : V → ℝ
  electric : Electric (Search.net D) a b F
  potential : F = grad (Search.net D) f
  positive : 0 < l.length
  lower : R.γ*l.length ≤ energy F
  upper : energy F ≤ l.length
  low : l.length ≤ r.H
  high : (r.H:ℝ) ≤ 16*l.length/R.γ
  cap : r.H ≤ L
  span : |r.hat-energy F| ≤ C.tolerance r.H
  aim : j < l.length → l.getVert j = u → |r.z-voltage l f j| ≤ C.tolerance r.H

namespace Installed
variable {C : Dial V} (h : C.Installed G p R L T)
include h

theorem observed (l : D.Walk a b) (hl : l.IsSubwalk p) (hn : 0 < l.length)
    (u : V) (j : ℕ) :
    miss (C.survey D u (a,b)) (fun r => Nonempty (C.Seen l R L u j r)) ≤ C.readRisk := by
  have hη := h.clock.precision.risk
  have ht := h.clock.precision.pos
  have ho := Search.net_ok D
  obtain ⟨F,hF,hup⟩ := exists_electric_le_path D (Search.net D) ho l
    (Walk.isPath_of_isSubwalk hl (p.isPath_of_length_eq_dist h.shortest))
  obtain ⟨f,hf⟩ := hF.2
  obtain ⟨r,hr,hlo⟩ := h.resists l hl hn
  have hlower := hlo.trans ((electric_resistance _ ho hr.2.1.distinct hF).2.2 _ hr.2.1)
  have hin := h.inside.sub hl
  apply miss_bind (h.range l hl hn) (by positivity : 0 ≤ C.P.η+3*C.P.η)
  rintro H ⟨hH,hu,hL⟩
  have hh : 1 ≤ H := hn.trans_le hH
  have hcap : H ≤ L := by omega
  have hs := h.clock.signal h.sub hh hcap (hin _ l.start_mem_support)
    (hin _ l.end_mem_support) ho hF
  apply miss_bind hs.reply (by positivity : 0 ≤ 3*C.P.η)
  intro r' hr'
  have hd := decodeR_error (by exact_mod_cast hh : (0:ℝ) < H) (energy_nonneg _)
    (hup.trans (Nat.cast_le.mpr hH)) hr'
  have ha : |decodeR H r'-energy F| ≤ C.tolerance H := by
    unfold tolerance
    linarith [mul_nonneg (Nat.cast_nonneg H) ht.le]
  have hm : miss ((coordinate C.P C.c H C.i D a b u).map Prod.fst)
      (fun z => j < l.length → l.getVert j = u → |z-voltage l f j| ≤ C.tolerance H) ≤
        3*C.P.η := by
    by_cases hj : j < l.length ∧ l.getVert j = u
    · rw [← hj.2]
      exact (miss_mono (fun _ hz _ _ => hz)).trans
        (h.clock.position h.sub hh hcap hin (length_eq_dist_of_subwalk h.shortest hl)
          hH ho hF hf hj.1.le).reply
    · apply (miss_mono (ok := fun _ => True) (fun _ _ h₁ h₂ => (hj ⟨h₁,h₂⟩).elim)).trans
      exact le_trans (by simp [miss] : _ ≤ (0:ℝ)) (by positivity)
  rw [miss,PMF.toOuterMeasure_map_apply]
  exact (miss_mono (fun z hz =>
    ⟨⟨F,f,hF,hf,hn,hlower,hup,hH,hu,hcap,ha,hz⟩⟩)).trans hm

end Installed
end Dial
end PathPrinting.Electrical
