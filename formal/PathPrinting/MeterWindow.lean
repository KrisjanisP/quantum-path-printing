module

public import PathPrinting.TableWindow
public import PathPrinting.PowerEnvelope
public import PathPrinting.WordLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash CutPlan
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {r L : ℕ}

theorem Search.repetitions (A : Search G) {a : ℕ}
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (hr : r ≤ 10*Nat.clog 2 (Fintype.card V))
    (hl : L ≤ 10^8*(Nat.clog 2 (Fintype.card V))^2)
    (hb : A.b ≤ 20*Nat.clog 2 (Fintype.card V))
    (hc : A.K ≤ 30*Nat.clog 2 (Fintype.card V))
    (hd : rounds V ≤ 14*Nat.clog 2 (Fintype.card V)) :
    let u := Nat.clog 2 (Fintype.card V)
    let δ := 1/(Fintype.card V:ℝ)^(a+128)
    A.freshDraws δ ≤ 10000*u^2 ∧ A.scanTrials δ ≤ sampleBound u ∧
      A.labelTrials Unit r δ ≤ sampleBound u ∧
      A.labelTrials (Search.TagId r L) r δ ≤ sampleBound u := by
  intro u δ
  have hu : 20 ≤ u := by unfold u; omega
  have hu' := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)
  have hw := (A.table_window hu hu' hr hl (Nat.zero_le _) hb hc hd).1
  have he : a+128 ≤ Nat.clog 2 (Fintype.card V)+128 := by omega
  have hk : A.freshDraws δ ≤ 10000*u^2 := draws_upper hn he hw
  obtain ⟨_,hs,hm,ht⟩ := A.table_window hu hu' hr hl hk hb hc hd
  exact ⟨hk,trials_upper hn he hs,trials_upper hn he hm,trials_upper hn he ht⟩

/-- The default seed fields have no effect: each trial replaces both
before its first traversal. The error parameter pays for the worst
number of possible calls, including the last check in every pass. -/
def controller (p : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    Meter (scheme p T (a+3)) (Direction.width (Fintype.card V))
      (SeedWalk.trials (Direction.confidence (Fintype.card V) (a+3))) :=
  ⟨fun _ => (0,0), f, c, fun _ => (0,0), 1/(Fintype.card V:ℝ)^(a+128)⟩

theorem controller_window (p : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (hn : 2 ≤ Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (ht : T ≤ 8*Fintype.card V) :
    let n := Fintype.card V
    let D := controller p T a c f
    let k := attempts n a
    D.peak ≤ factorLimit (Nat.clog 2 n) ∧
    ((k+1:ℕ):ℝ)*D.allowance ≤ sweepRate n * Real.sqrt ((p.length:ℝ)*Terminal.volume G s c) ∧
    ((k+1:ℕ):ℝ)*D.passRisk T ≤ 1/(n:ℝ)^a := by
  intro n D k
  let u := Nat.clog 2 n
  let Q := scheme p T (a+3)
  let r := Direction.width n
  let L := SeedWalk.trials (Direction.confidence n (a+3))
  obtain ⟨hN,hL,hl,hk,hd,_,_,hH⟩ := scheme_window p T a ht ha
  have hpeak : D.peak ≤ factorLimit u := by
    apply Finset.sup_le
    intro i _
    let A := D.gauge i
    have hb : A.b ≤ 20*u := hH (min i Q.m)
    have hc : A.K ≤ 30*u := by
      refine (componentIndex_le (Fintype.card V) A.b (∑ v, D.c v)).trans ?_
      change 5 + A.b + u ≤ _
      have hu : 20 ≤ u := by unfold u n; omega
      omega
    have hr : r ≤ 10*u := le_rfl
    obtain ⟨hk',hs,hm,ht'⟩ := A.repetitions hn ha hr hl hb hc hd
    change A.coefficient (A.scanTrials _) (A.freshDraws _) +
      (r+1)*A.labelTrials Unit r _*156 + (r+1)*A.labelTrials (Search.TagId r L) r _*156 ≤ _
    simp only [factorLimit,Search.coefficient,Search.followTests]
    gcongr <;> first | exact hs | exact hk' | exact hm | exact ht'
  refine ⟨hpeak,?_,?_⟩
  · let w := Real.sqrt ((p.length:ℝ)*Terminal.volume G s c)
    have hp : (D.peak:ℝ) ≤ factorLimit u := Nat.cast_le.mpr hpeak
    have hpass : 0 ≤ passRate n := by unfold passRate; positivity
    have hw : 0 ≤ w := Real.sqrt_nonneg _
    change ((k+1:ℕ):ℝ)*(D.peak*64*(passRate n*w)) ≤ _
    calc
      _ ≤ ((u^2+1:ℕ):ℝ)*(factorLimit u*64*(passRate n*w)) := by gcongr
      _ = _ := by simp only [sweepRate,w,u]; ring
  · have hu := clog_le_size n
    have hm := Nat.pow_le_pow_left hu 2
    have h := retry_risk (a := a) hn (hN.trans (Nat.mul_le_mul_left _ hu))
      (hL.trans hm) (hk.trans hm) ht
    rw [mul_assoc] at h
    exact h

end PathPrinting.Forest
