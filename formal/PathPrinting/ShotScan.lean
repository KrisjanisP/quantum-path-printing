module

public import PathPrinting.FirstDialogue
public import PathPrinting.BallReadRows

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Dialogue Schedule Finset

variable (P : Settings)

def scanRead : Dialogue P.readMenu P.Reading :=
  (through test (List.finRange (P.clocks+1))).bind fun o =>
    let i := o.getD (Fin.last P.clocks)
    .ask (i,true) fun a => .stop (i,a)
where
  test (i : Fin (P.clocks+1)) : Dialogue P.readMenu Bool :=
    .ask (i,false) fun (a : ℝ) => .stop (decide (a ≤ P.θ/2))

theorem scanRead_once : P.scanRead.Once (fun _ => True) := by
  have ho := through_once (scanRead.test P) (fun i z => z = (i,false))
    (fun _ => ⟨rfl,fun _ => trivial⟩)
    (fun _ _ _ h g => congrArg Prod.fst (h.symm.trans g)) _ (List.nodup_finRange _)
  rw [scanRead]
  apply ho.bind (T := fun z : Index P.clocks => z.2 = true)
  · intro o
    exact ⟨rfl,fun _ => trivial⟩
  · exact fun _ _ => trivial
  · exact fun _ _ => trivial
  · rintro _ ⟨i,_,rfl⟩ h
    cases h

theorem scanRead_spec (e : Index P.clocks → ℝ) :
    (P.scanRead.eval e,P.scanRead.fee (fun _ _ => 0) e) = P.report e := by
  have hs := through_spec (fun i w => w (i,false)) (P.θ/2) (scanRead.test P)
    (fun _ _ => 0) e (by
      intro i
      change decide (e (i,false) ≤ P.θ/2) = true ↔ _
      exact decide_eq_true_iff)
  have hj : first (K := P.clocks) (fun z => e (z.1,false)) (P.θ/2) =
      first e (P.θ/2) := by
    have ha : accepted (fun z => e (z.1,false)) (P.θ/2) = accepted e (P.θ/2) := by
      ext i
      simp [accepted]
    simp only [first,ha]
  have hp (i : Fin (P.clocks+1)) :
      (scanRead.test P i).fee (fun _ _ => 0) e = P.shots * steps (tick i) P.bits := by
    simp [scanRead.test,Dialogue.fee,readMenu]
  simp only [hj,hp] at hs
  obtain ⟨he,hf⟩ := Prod.mk.inj hs
  rw [scanRead,eval_bind,fee_bind,he,hf]
  simp only [report,eval,Dialogue.fee,readMenu,Nat.add_zero]
  let i := (first e (P.θ/2)).getD (Fin.last P.clocks)
  refine Prod.ext rfl ?_
  change (∑ j ∈ Iic i, P.shots * steps (tick j) P.bits) + P.shots * steps (tick i) P.bits =
    Schedule.work P.bits 1 P.shots i
  rw [Schedule.work,Nat.mul_add,one_mul,Finset.mul_sum,Nat.range_succ_eq_Iic,
    ← Fin.map_valEmbedding_Iic i,Finset.sum_map,Fin.valEmbedding_apply]

end PathPrinting.Balls.Settings
