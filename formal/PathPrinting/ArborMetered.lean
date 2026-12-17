module

public import PathPrinting.ArborBlankRate

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D l j K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}
  {price : ℕ → ℝ} {cap δ : ℝ}

def Meter.Pays (a D l j : ℕ) (time : ℝ) (z : Meter n) :=
  z.previous.Detailed a D l time j ∧
    ∀ Q request, (z.cost a Q request:ℝ) ≤
      (multiplier (digits n) l (loading n D (stretch j Q))
        (pencil (digits n)) (bump n Q request):ℝ)*time +
        startup (population n) a (bump n Q request)

theorem Meter.pays {z : Meter n} {time : ℝ} (h : z.previous.Detailed a D l time j)
    (hb : z.2.2 ≤ blankRate n * z.previous.report.2.2) : z.Pays a D l j time :=
  ⟨h,fun Q request =>
    (Nat.cast_le.mpr (z.cost_le hb a Q request)).trans (h.2.2 Q (bump n Q request))⟩

/-- In addition to the complete projected receipt, price both blank
tests on the very same paths as success and timeout. -/
structure Metered (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M j : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Meter n)) : Prop where
  base : Detailed hr ha D l K M price cap δ (p.send Meter.previous) j
  support : ∀ y ∈ p.support, y.1.Pays a D l j (cap+1) ∧
    y.1.2.2 ≤ blankRate n * y.1.previous.report.2.2
  success : G.dist s t ≤ K →
    p.Meets (fun z => Printed G s t z.1 ∧ z.Pays a D l j (price (G.dist s t)))
      (price (G.dist s t)) δ

theorem Detailed.metered {hne : s ≠ t} {R : Rig s t ha D} {d : Dirty s t ha D}
    {f : Feed s t ha D} {g : Feed.Normal f} {hk : K ≤ population n} {hm : M ≤ 2*(population n)^2}
    (v : Detailed hr ha D l K M price cap δ (Feed.play hne R d f g hk hm) j) :
    Metered hr ha D l K M j price cap δ (Feed.meter hne R d f g hk hm) := by
  rw [← Feed.meter_project] at v
  refine ⟨v,?_,?_⟩
  · intro y hy
    have hb := Feed.meter_bound hne R d f g hk hm y hy
    have hz := v.support (y.1.previous,y.2) ((PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩)
    exact ⟨Meter.pays hz.2.2.2.1 hb,hb⟩
  · intro h
    have he := v.success h
    rw [Paid.meets_send_iff] at he
    refine le_trans (Confidence.miss_support ?_) he
    rintro y hy ⟨⟨hp,hb⟩,ht⟩
    exact ⟨⟨hp,Meter.pays hb (Feed.meter_bound hne R d f g hk hm y hy)⟩,ht⟩

end PathPrinting.Forest.Arbor
