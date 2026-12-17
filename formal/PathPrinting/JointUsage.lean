module

public import PathPrinting.JointScript
public import PathPrinting.QueryModels

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t} {price : ℕ → ℝ}
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}
  {h : P.Fitted S label E} {hd : P.Priced U} {hb : B.Supplies O S}

/-- The two costs refer to the same history, including when a failed
measurement changes the number and type of later instructions. -/
def ScriptPrice (hr : G.Reachable s t) (D : ℕ)
    (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
    (price : ℕ → ℝ) (l K : ℕ)
    (law : Paid (((Option Bool × List V) × ℕ) × Reader.Counts)) :=
  let n := Fintype.card V
  let M := 2*D*n
  let t₀ := price (G.dist s t)
  law.send Prod.fst = scaleRun P.machine K M ∧
    (∀ z ∈ law.support,
      Reader.Inventory l z.2 z.1.2 ∧ z.2 ≤ powerCutoff n K M ∧
      z.1.1.2 ≤ 5*z.2+startup n a ∧ z.1.1.1.2.length ≤ z.1.1.2) ∧
    (G.dist s t ≤ K →
      law.Meets (fun y =>
        Flat.OnTime (Printed G s t) t₀ (startup n a) y.1 ∧
        (y.2.1:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*t₀ ∧
        (y.2.2:ℝ) ≤ ((12*(l+1)+4:ℕ):ℝ)*t₀) t₀ (1/(n:ℝ)^a))

theorem TracedQueries.joint (ht : TracedQueries price h hd hb)
    (m : Scratch (Nat.clog 2 (Fintype.card V))) {K : ℕ} (hk : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let M := 2*D*n
    let k := limit n a K M
    let y := (scaleLoad P.machine K M,m)
    Flat.Safe (h.oracle hd hb) k y (powerCutoff n K M) ∧
      ScriptPrice hr D P price l K (h.auditRun hd hb k y) := by
  intro n M k y
  obtain ⟨hs,hp⟩ := ht m K hk
  obtain ⟨he,hc,hg⟩ := hp
  have proj := h.audit_project hd hb k y
  rw [← proj] at he hc hg
  refine ⟨hs,?_,?_,?_⟩
  · rw [Paid.send_send] at he
    exact he
  · intro z hz
    have hmem : ((z.1.1,z.1.2.1),z.2) ∈
        ((h.auditRun hd hb k y).send (fun z => (z.1,z.2.1))).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩
    obtain ⟨hw,_,hstep,hout⟩ := hc _ hmem
    exact ⟨h.audit_inventory hd hb k y z hz,hw,hstep,hout⟩
  · intro hK
    have hgood := hg hK
    rw [Paid.meets_send_iff] at hgood
    apply le_trans (Confidence.miss_support ?_) hgood
    rintro z hz ⟨⟨hok,hq⟩,hw⟩
    have hloc : (z.1.2.2:ℝ) ≤ ((12*(l+1)+4:ℕ):ℝ)*(z.2:ℝ) := by
      exact_mod_cast (h.audit_inventory hd hb k y z hz).bound.2
    exact ⟨⟨hok,hq,hloc.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))⟩,hw⟩

end PathPrinting.Forest
