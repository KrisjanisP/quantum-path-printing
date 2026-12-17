module

public import PathPrinting.ShotFacing
public import PathPrinting.ShotBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid

/-- The zero-shot row has mean zero. Otherwise the threshold is inclusive. -/
def Board.half {m : ℕ} (a : Fin (m+1)) : Bool :=
  decide (0 < m ∧ m ≤ 2*a.val)

theorem Board.half_eq {m : ℕ} (a : Fin (m+1)) :
    Board.half a = decide ((1/2:ℝ) ≤ (a.val:ℝ)/m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Board.half,decide_eq_true_eq]
  by_cases h : 0 < m
  · rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) (by exact_mod_cast h : (0:ℝ) < m),
      one_mul,mul_comm (a.val:ℝ),and_iff_right h]
    exact_mod_cast Iff.rfl
  · have hm : m = 0 := by omega
    simp [hm]

namespace Dial

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {w : Bounds}
  (S : Socket G I) (C : Dial V) (r : Reserve w G D C.P) (hl : 4+C.K+C.g ≤ 5*w.N)

def valid (L H : ℕ) := H = 2^Nat.log 2 H ∧ Nat.log 2 H ≤ L

instance (L H : ℕ) : Decidable (valid L H) := by unfold valid; infer_instance

theorem valid_of_height {L H : ℕ} (h : HeightAt H L) : valid L H := by
  obtain ⟨q,rfl,hq⟩ := h
  simp [valid,Nat.log_pow (by decide : 1 < 2),hq]

/-- The height search keeps one exponent, while paying for every row. -/
def heightJob (s : V × V) :
    Job (stock S C.c w) 0 1 0 (searchHeight C.P C.c C.i D C.K C.g s.1 s.2) := by
  let t (j : Fin (C.K+1)) := C.probeJob (d := 0) S Nat.one_pos s.1 s.2 j.val
    (r.current (by omega))
  let key (a j : Fin (C.K+1)) (v : Fin (C.P.shots+1)) := Board.visit a j (Board.half v)
  refine (((Job.foldJob _ t key (Fin.last C.K)).cast (Nat.mul_zero _)).map
    (fun j => 2^(2+j.val+C.g))).same ?_
  unfold searchHeight
  simp_rw [← C.countProbe_eq]
  rw [← collect_send (fun j : Fin (C.K+1) => C.countProbe D s.1 s.2 (2^j.val))
    (fun _ z => (z.val:ℝ) / C.P.shots),send_send,send_send]
  congr 1
  funext z
  congr 3
  apply Board.visit_eq (fun j => Board.half (z j))
  intro j
  simp only [j.isLt,↓reduceDIte,Board.half_eq]

def heightRead (s : V × V) :
    FixedRead (stock S C.c w) ((C.K+1)*C.stride) (C.height D s) :=
  FixedRead.settle (C.heightJob S r hl s)
    ((Bound.collect (fun i : Fin (C.K+1) => C.shared_bound D (2^i.val) s.1 s.2)).send _)

def coordRead (a b u : V) (q : ℕ) (hq : q ≤ 5*w.N) :
    FixedRead (stock S C.c w) (3*C.stride)
      ((coordinate C.P C.c (2^q) C.i D a b u).map Prod.fst) :=
  FixedRead.settle (C.coordJob S Nat.one_pos a b u q (r.current hq))
    (C.coord_with (C.rated r).base ⟨q,rfl,hq⟩ a b u).2

def surveyRead (u : V) (s : V × V) :
    FixedRead (stock S C.c w) (surveyUnits C.K*C.stride) (C.survey D u s) := by
  rw [surveyUnits,Nat.add_mul,Nat.add_mul 1,one_mul]
  unfold survey
  apply (C.heightRead S r hl s).bindIf (valid (2+C.K+C.g))
    (fun _ hs => valid_of_height (C.height_exponent D s hs)) ⟨1,0,0⟩
  intro H h
  have hq : Nat.log 2 H ≤ 5*w.N := h.2.trans (by omega)
  rw [h.1]
  apply (FixedRead.settle (C.ratioJob S Nat.one_pos s.1 s.2 _ (r.current hq))
    (C.ratio_with (C.rated r).base ⟨_,rfl,hq⟩ _ _).2).bind
  exact fun _ => (C.coordRead S r s.1 s.2 u _ hq).map _

def finalRead (e : D.edgeSet) (u : V) (s : V × V) :
    FixedRead (stock S C.c w) (((C.K+1)+(1+1))*C.stride) (C.final D e u s) := by
  rw [Nat.add_mul,Nat.add_mul 1,one_mul]
  unfold final
  apply (C.heightRead S r hl s).bindIf (valid (2+C.K+C.g))
    (fun _ hs => valid_of_height (C.height_exponent D s hs)) (0,0)
  intro H h
  have hq := h.2
  rw [h.1]
  unfold endMeter
  rw [← show 2^(2+Nat.log 2 H) = 4*2^Nat.log 2 H from pow_add 2 2 _]
  apply FixedRead.settle
  · apply (C.sharedJob S Nat.one_pos s.1 s.2 _ (r.along e (by omega))).seq (b := 0)
    intro a
    split
    · exact (C.sharedJob S Nat.one_pos s.1 u _ (r.along e (by omega))).map _
    · exact Job.pure _
  · apply (C.shared_bound _ _ _ _).seq
    intro a
    split
    · exact (C.shared_bound _ _ _ _).send _
    · exact ret_bound _ _

end Dial
end PathPrinting.Electrical
