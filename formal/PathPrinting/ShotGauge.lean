module

public import PathPrinting.ShotFinal

@[expose] public section
namespace PathPrinting.Electrical
open Paid

namespace Board

/-- One measured exponent and four counts. The resistance and the
coordinate use separate shots, even for the common pair of pins. -/
abbrev Datum (m L : ℕ) := Fin (L+1) × Sample m × Triple m

variable {m L : ℕ}

def bin (L H : ℕ) : Fin (L+1) := Fin.clamp (Nat.log 2 H) L

theorem bin_eq {H : ℕ} (h : Dial.HeightAt H L) : 2^(bin L H).val = H := by
  have hv := Dial.valid_of_height h
  simpa only [bin,Fin.clamp,Nat.min_eq_left hv.2] using hv.1.symm

def qres (H : ℕ) (a : Sample m) : ℚ := H * ((frac a).1 / ((frac a).2 : ℚ))

def qpos (H : ℕ) (v : Triple m) : ℚ :=
  (qres H v.1 + qres H v.2.1 - qres H v.2.2)/2

theorem qres_eq (H : ℕ) (a : Sample m) : (qres H a : ℝ) = decodeR H (signal a) := by
  rw [frac_eq]
  simp [qres]

theorem qpos_eq (H : ℕ) (v : Triple m) : (qpos H v : ℝ) = reading H v := by
  simp [qpos,qres_eq,reading,decodeZ]

def heightOf (v : Datum m L) : ℕ := 2^v.1.val
def qhat (v : Datum m L) : ℚ := qres (heightOf v) v.2.1
def qz (v : Datum m L) : ℚ := qpos (heightOf v) v.2.2

theorem qhat_nonneg (v : Datum m L) : 0 ≤ qhat v := by
  unfold qhat qres
  positivity

noncomputable def unpack (v : Datum m L) : Reading := ⟨heightOf v,qhat v,qz v⟩

end Board

noncomputable section
namespace Dial
open Board

variable {V I : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V} (C : Dial V)

theorem sample_bound (D : SimpleGraph V) (x y : V) (H : ℕ) :
    Bound (C.sampleRatio D x y H) C.stride := by
  unfold sampleRatio
  split
  · exact ret_bound _ _
  · exact (C.count_bound _ _ _ _).send _

theorem triplet_bound (D : SimpleGraph V) (x y u : V) (H : ℕ) :
    Bound (C.triplet D x y u H) (3*C.stride) := by
  rw [show 3*C.stride = C.stride+(C.stride+C.stride) by omega]
  exact (C.sample_bound D x y H).seq fun _ => (C.sample_bound D x u H).seq fun _ =>
    (C.sample_bound D y u H).send _

theorem triplet_read (D : SimpleGraph V) (x y u : V) (H : ℕ) :
    ((C.triplet D x y u H).map Prod.fst).map (reading H) =
      (coordinate C.P C.c H C.i D x y u).map Prod.fst := by
  rw [← C.triplet_eq]
  simp only [send,PMF.map_comp,Function.comp_def]

def poll (D : SimpleGraph V) (L : ℕ) (u : V) (s : V × V) :
    PMF (Datum C.P.shots L) :=
  ((C.height D s).map (bin L)).bind fun j =>
    ((C.sampleRatio D s.1 s.2 (2^j.val)).map Prod.fst).bind fun a =>
      ((C.triplet D s.1 s.2 u (2^j.val)).map Prod.fst).map fun t => (j,a,t)

theorem poll_eq (D : SimpleGraph V) {L : ℕ} (hl : 2+C.K+C.g ≤ L) (u : V) (s : V × V) :
    (C.poll D L u s).map unpack = C.survey D u s := by
  rw [poll,survey,PMF.bind_map,PMF.map_bind]
  apply Paid.bind_support
  intro H hH
  have he := bin_eq ((show HeightAt H (2+C.K+C.g) from C.height_exponent D s hH).mono hl)
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,unpack,qhat,qz,heightOf,he,
    qres_eq,qpos_eq,← C.sampleRatio_eq,← C.triplet_eq,send,PMF.bind_map]

variable [Fintype I] {w : Bounds} (S : Socket G I) (r : Reserve w G D C.P)

def readTriple (x y u : V) (q : ℕ) (hq : q ≤ 5*w.N) :
    FixedRead (stock S C.c w) (3*C.stride) ((C.triplet D x y u (2^q)).map Prod.fst) :=
  FixedRead.settle (C.tripletJob S Nat.one_pos x y u q (r.current hq)) (C.triplet_bound _ _ _ _ _)

def pollRead (hl : 4+C.K+C.g ≤ 5*w.N) (u : V) (s : V × V) :
    FixedRead (stock S C.c w) (surveyUnits C.K*C.stride) (C.poll D (5*w.N) u s) := by
  rw [surveyUnits,Nat.add_mul,Nat.add_mul 1,one_mul,poll]
  apply ((C.heightRead S r hl s).map (bin (5*w.N))).bind
  intro j
  have hj : j.val ≤ 5*w.N := Nat.le_of_lt_succ j.isLt
  apply (FixedRead.settle (C.sampleJob S Nat.one_pos s.1 s.2 j.val (r.current hj))
    (C.sample_bound _ _ _ _)).bind
  exact fun a => (C.readTriple S r s.1 s.2 u j.val hj).map fun t => (j,a,t)

end Dial
end
end PathPrinting.Electrical
