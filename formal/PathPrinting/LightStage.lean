module

public import PathPrinting.LightTrial
public import PathPrinting.LightFixed

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Confidence Forest Paid

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {b : Batch} {L : ℕ}
  {T Z δ μ : ℝ}

/-- Select occurrences once; scan in trial order, testing both directions
only for live retained trials. The predicate about the witness appears
only in the theorem below. -/
def light (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch) :=
  (C.selection D x y b.K b.count (b.keep R) b.drawPrice).seq fun z =>
    (collect b.count (C.trial D x y R z.2.2 b z.2.1 z.1)).send (firstPass b.count)

def lightTime (b : Batch) (T : ℝ) :=
  (b.count:ℝ)*b.drawPrice + b.count*(((b.K:ℝ)+1)*T) + b.count*(2*b.time T)

def lightRisk (C : Dial V) (b : Batch) (δ : ℝ) :=
  ((b.K:ℝ)+2)*δ + b.count*(((b.K:ℝ)+1)*C.P.η) + b.count*(2*C.allowance δ)

def Outcome (p : D.Walk x y) (R : Rules) (Z : ℝ) : Option (V × V) → Prop
  | none => lightRate R.q R.D R.ξ*p.length < (p.length:ℝ)-Z
  | some s => Forward p R s

theorem Installed.scan (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
    (hr : IsResistance D x y Z) (d : Fin b.count → Option D.edgeSet) (t : Finset ℕ) (B : ℝ)
    (hs : Selected p (Search.net D) R.D R.ξ R.q Z b.K b.count (b.keep R) (batchStream d) (t,B)) :
    Meets ((collect b.count (C.trial D x y R B b t d)).send (firstPass b.count))
      (Outcome p R Z) (b.count*(2*b.time T)) (b.count*(2*C.allowance δ)) := by
  have hw := collect_pass (requiredAt p R B b t d) _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (h.allowance_nonneg hc)) (h.trial_meets hc hr hs.2.2.1 t d)
  apply hw.weaken _ le_rfl le_rfl
  rintro (_|s) hz
  · apply lt_of_not_ge
    intro hsmall
    obtain ⟨j,hj,e,he,i,hi⟩ := hs.2.2.2 hsmall
    have hj' := (mem_occurrences.mp (hs.1 hj)).1
    exact hz ⟨⟨j,hj'⟩,hj,e,by simpa [batchStream,hj'] using he,i,hi⟩
  · exact hz

/-- Finite first-stage correctness at a calibrated clock. The supplied
draw and repeated-run charges are tariffs. This is a probability and
selection result; no physical cost guarantee for those tariffs. -/
theorem Installed.light_stage (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
    (hp : Witness p μ) (hm : 0 < μ) (hq : R.q = quota μ R.γ)
    (hr : IsResistance D x y Z) :
    Meets (C.light D x y R b) (Outcome p R Z) (lightTime b T) (C.lightRisk b δ) := by
  have hh : (p.length:ℝ) ≤ (2:ℝ)^b.K := by exact_mod_cast hc.main
  have hs := h.selection_meets hp hc.positive hm hc.budget.precise.fit hq hh
    hc.upper hc.scale hc.edge hc.small hc.risk hc.count hc.batch_log
    (show b.keep R = ⌈R.q*b.count⌉₊ from rfl) hr b.drawPrice
  have := h.allowance_nonneg hc
  apply hs.seq (by positivity : 0 ≤ b.count*(2*C.allowance δ))
  rintro ⟨d,t,B⟩ ht
  exact h.scan hc hr d t B ht

end PathPrinting.Electrical.Dial
