module

public import PathPrinting.ProbeSlack

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Dialogue Schedule
variable (K J n : ℕ)

def halfBit (v : ℝ) := decide (1/2 ≤ v)

def scaleScan : Dialogue (menu (Scales K) J n) ℕ :=
  (through (fun i => readAt J n i halfBit) (List.finRange (scaleCap K+1))).bind
    fun o => .stop (2 * 2^(o.getD (Fin.last (scaleCap K))).val)

def rootScan : Dialogue (menu (Fin 1) J n) (Fin 1 → Bool) :=
  (readAt J n (0 : Fin 1) (fun v => decide (1/4 < v))).bind fun b => .stop (fun _ => b)

theorem rootScan_once : (rootScan J n).Once (fun _ => True) := by
  rw [rootScan]
  exact (readAt_once _ _ _ _).bind (T := fun _ => False) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ h => h)

theorem scaleScan_once : (scaleScan K J n).Once (fun _ => True) := by
  have ho := through_once (fun i : Scales K => readAt J n i halfBit)
    (fun i z => z.1 = i) (fun i => readAt_once _ _ _ _)
    (fun _ _ _ h g => h.symm.trans g) _ (List.nodup_finRange _)
  rw [scaleScan]
  exact ho.bind (T := fun _ => False) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ h => h)

theorem rootScan_spec (e : Matrix (Fin 1) J) :
    ((rootScan J n).eval e,(rootScan J n).fee (probeSlack J n _) e) =
      (fun i => passes (e i), ∑ i, powers n (e i)) := by
  obtain ⟨he,hf⟩ := readAt_spec J n (0 : Fin 1) (fun v => decide (1/4 < v)) e
  rw [rootScan,eval_bind,fee_bind,he,hf,eval,fee,Nat.add_zero,Fin.sum_univ_one]
  refine Prod.ext (funext fun i => ?_) rfl
  rw [Subsingleton.elim i (0 : Fin 1)]
  rfl

/-- Every reply table gives the same scale and charge as the two
prefixes in the analytical model. A miss uses the last available scale. -/
theorem scaleScan_spec (e : Matrix (Scales K) J) :
    ((scaleScan K J n).eval e,(scaleScan K J n).fee (probeSlack J n _) e) =
      (choose e,cost n e) := by
  let r := fun i : Scales K => readAt J n i halfBit
  let f := fun i : Scales K => fun w : Matrix (Scales K) J => -reading (w i)
  have he := through_spec f (-(1/2)) r (probeSlack J n _) e (by
    intro i
    rw [show (r i).eval e = _ from (readAt_spec J n i halfBit e).1]
    simp [halfBit,f])
  have hf (i : Scales K) : (r i).fee (probeSlack J n _) e = powers n (e i) :=
    (readAt_spec J n i halfBit e).2
  have hc : (first (K := scaleCap K) (fun z => f z.1 e) (-(1/2))).getD
      (Fin.last (scaleCap K)) = crossing (fun i => reading (e i)) :=
    crossing_first (fun i => reading (e i))
  simp only [hf,hc] at he
  obtain ⟨hi,hp⟩ := Prod.mk.inj he
  unfold r at hi hp
  simp only [scaleScan,eval_bind,fee_bind,eval,fee,Nat.add_zero,hi,hp,hc,choose,cost,
    chosenScale,prefixWork]

end PathPrinting.Forest.Terminal
