module

public import PathPrinting.MixedLedger
public import PathPrinting.PriceExponent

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

/-- A single probability bound. The power invoice is retained, and
the other bounds refer to the very same execution and output stream. -/
def LedgerPrice (hr : G.Reachable s t) (D : ℕ)
    (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
    (price : ℕ → ℝ) (l K : ℕ) (Q : Tariff) (δ : ℝ)
    (law : Paid (((Option Bool × List V) × ℕ) × Charges)) :=
  let n := Fintype.card V
  let M := 2*D*n
  let t₀ := price (G.dist s t)
  let u := Q.rate (Nat.clog 2 n) l
  let b := pairWidth n a
  let v := b+2
  law.send Prod.fst = scaleRun P.machine K M ∧
    (∀ z ∈ law.support,
      Charges.Accounted l u z.2 z.1.2 ∧ z.2 ≤ powerCutoff n K M ∧
      z.1.1.2 ≤ 5*z.2+startup n a ∧
      z.1.2.2.2.2.1 = z.1.1.1.2.length ∧ z.1.2.2.2.2.2 = z.1.1.2 ∧
      Charges.total b z.1.2 ≤ (u+5*v)*powerCutoff n K M + v*startup n a) ∧
    (G.dist s t ≤ K →
      law.Meets (fun y =>
        Flat.OnTime (Printed G s t) t₀ (startup n a) y.1 ∧
        (y.2.1.1:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*t₀ ∧
        (y.2.1.2:ℝ) ≤ ((12*(l+1)+4:ℕ):ℝ)*t₀ ∧
        (Charges.total b y.2:ℝ) ≤ ((u:ℝ)+5*v)*t₀+v*startup n a) t₀ δ)

theorem TracedQueries.ledger (ht : TracedQueries price h hd hb)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2)
    (Q : Tariff) (m : Scratch (Nat.clog 2 (Fintype.card V)))
    {K : ℕ} (hk : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let M := 2*D*n
    let k := limit n a K M
    let y := (scaleLoad P.machine K M,m)
    Flat.Safe (h.oracle hd hb) k y (powerCutoff n K M) ∧
      LedgerPrice hr D P price l K Q (1/(n:ℝ)^a) (h.ledger hd hb Q k y) := by
  intro n M k y
  let u := Q.rate (Nat.clog 2 n) l
  let b := pairWidth n a
  let v := b+2
  let t₀ := price (G.dist s t)
  obtain ⟨hs,he,hc',hg⟩ := ht m K hk
  rw [← h.ledger_calls hd hb Q k y] at he hc' hg
  refine ⟨hs,?_,?_,?_⟩
  · rw [Paid.send_send] at he
    exact he
  · intro z hz
    obtain ⟨hx,hw,hi⟩ := h.ledger_support hd hb Q ha hc k y z hz
    obtain ⟨hm,_,ht',_⟩ := hc' ((z.1.1,z.1.2.1.1),z.2)
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩)
    refine ⟨hx,hm,ht',hw,hi,?_⟩
    have hstep : z.1.2.2.2.2.2 ≤ 5*powerCutoff n K M+startup n a :=
      hi.le.trans (ht'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _))
    exact (hx.bound b).trans ((Nat.add_le_add (Nat.mul_le_mul_left u hm)
      (Nat.mul_le_mul_left v hstep)).trans (le_of_eq (by ring)))
  · intro hK
    have hh := hg hK
    rw [Paid.meets_send_iff] at hh
    refine le_trans (Confidence.miss_support ?_) hh
    rintro z hz ⟨⟨⟨ho,hs'⟩,hq⟩,hw⟩
    obtain ⟨hx,_,hi⟩ := h.ledger_support hd hb Q ha hc k y z hz
    have hl : (z.1.2.1.2:ℝ) ≤ ((12*(l+1)+4:ℕ):ℝ)*(z.2:ℝ) := by
      exact_mod_cast hx.inventory.bound.2
    refine ⟨⟨⟨ho,hs'⟩,hq,hl.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)),?_⟩,hw⟩
    have hd' := hx.bound b
    rw [hi] at hd'
    calc
      _ ≤ u*(z.2:ℝ)+v*(z.1.1.2:ℝ) := by exact_mod_cast hd'
      _ ≤ u*t₀+v*(5*t₀+startup n a) := add_le_add
        (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg _))
      _ = _ := by ring

theorem LedgerPrice.weaken {K : ℕ} {Q : Tariff} {δ δ' : ℝ}
    {law : Paid (((Option Bool × List V) × ℕ) × Charges)}
    (hp : LedgerPrice hr D P price l K Q δ law) (he : δ ≤ δ') :
    LedgerPrice hr D P price l K Q δ' law :=
  ⟨hp.1,hp.2.1,fun hK => (hp.2.2 hK).weaken (fun _ h => h) le_rfl he⟩

end PathPrinting.Forest
