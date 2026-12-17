module

public import PathPrinting.LightFirst

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Balls Paid

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {A : Kit} {R : Rules} {M ε T r Z μ : ℝ} {c : V → ℕ}

abbrev Setting (A : Kit) := ℕ × Fin (A.P.clocks+1)

def prepare (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (x y : V) : Paid A.Setting :=
  (A.preliminary G c x y).seq fun k =>
    (A.P.calibrate G c x y (A.heightCap k)).send fun z => (k,z.1)

def Live (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (p : D.Walk x y)
    (R : Rules) (T : ℝ) (z : A.Setting) :=
  z.1 ≤ A.b.K ∧ (A.dial c z.1 z.2).Installed G p R (A.heightCap z.1) T ∧
    (A.dial c z.1 z.2).Configured p R (A.heightCap z.1) (A.batch z.1) A.δ

/-- Keep the measured setting for the continuation after abstention.
The witness, deficit, profile and error certificate are not inputs. -/
def assess (A : Kit) (G D : SimpleGraph V) (c : V → ℕ) (x y : V) (R : Rules) :
    Paid (A.Setting × Option (V × V)) :=
  (A.prepare G c x y).seq fun z =>
    ((A.dial c z.1 z.2).light D x y R (A.batch z.1)).send (Prod.mk z)

def price (A : Kit) (T : ℝ) :=
  (((A.P.levels:ℝ)+1)*T + T) + Dial.lightTime A.b T

namespace Fits
variable (h : A.Fits R M ε)
include h

theorem prepare_meets (hT : 0 ≤ T) (hc : A.Local G c x y R p.length T)
    (hd : 0 < p.length) (hn : p.length ≤ A.b.n) (hr : IsResistance G x y r)
    (hl : R.γ*p.length ≤ r) (hu : r ≤ p.length) (hDG : D ≤ G)
    (hp : p.length = D.dist x y) (hs : Locality.Resists p R.γ) :
    Meets (A.prepare G c x y) (A.Live G c p R T) (((A.P.levels:ℝ)+1)*T+T)
      (((A.P.levels:ℝ)+1)*A.P.batchRisk + A.P.batchRisk) := by
  apply (h.initial hT hc hd hn hr hl hu).seq h.batch_nonneg
  intro k hk
  apply (hc _ (Nat.one_le_pow _ _ (by decide)) (h.radius hk)).send
  intro z hz
  exact ⟨hk.max,h.install hDG hp hs hk hz.1,h.configured c z.1 hn hd hk⟩

theorem assess_meets (hT : 0 ≤ T) (hc : A.Local G c x y R p.length T)
    (hd : 0 < p.length) (hn : p.length ≤ A.b.n) (hr : IsResistance G x y r)
    (hl : R.γ*p.length ≤ r) (hu : r ≤ p.length) (hDG : D ≤ G)
    (hp : Witness p μ) (hs : Locality.Resists p R.γ)
    (hm : 0 < μ) (hq : R.q = quota μ R.γ) (hz : IsResistance D x y Z) :
    Meets (A.assess G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ Dial.Outcome p R Z z.2) (A.price T) ε := by
  have hrisk : ((A.P.levels:ℝ)+1)*A.P.batchRisk + A.P.batchRisk + A.risk A.b.K ≤ ε :=
    by rw [add_assoc]; exact h.total
  refine Meets.weaken ?_ (fun _ hz => hz) le_rfl hrisk
  apply (h.prepare_meets hT hc hd hn hr hl hu hDG hp.1 hs).seq (h.risk_nonneg _)
  rintro ⟨k,i⟩ hgood
  obtain ⟨hk,hi,hb⟩ := hgood
  have htime : Dial.lightTime (A.batch k) T ≤ Dial.lightTime A.b T := by
    change k ≤ A.b.K at hk
    simp only [Dial.lightTime,batch,Batch.time]
    gcongr
  apply ((hi.light_stage hb hp hm hq hz).weaken (fun _ h' => h') htime (h.risk_le hk c i)).send
  exact fun _ hh => ⟨⟨hk,hi,hb⟩,hh⟩

end Fits
end PathPrinting.Electrical.Kit
