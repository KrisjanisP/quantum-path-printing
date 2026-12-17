module

public import PathPrinting.QueryTable
public import PathPrinting.RawModel
public import PathPrinting.RawPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

variable {V A : Type} [Fintype V] [Fintype A] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t} {price : ℕ → ℝ}
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}
  {h : P.Fitted S label E} {hd : P.Priced U} {hb : B.Supplies O S}

/-- The third observation is now the count of ordinary `.call` tokens
executed on this run. Each script includes the reverse sweep. -/
def TracedQueries (price : ℕ → ℝ) (h : P.Fitted S label E) (hd : P.Priced U)
    (hb : B.Supplies O S) :=
  let n := Fintype.card V
  let M := 2*D*n
  let R := h.oracle hd hb
  ∀ (m : Scratch (Nat.clog 2 n)) (K : ℕ), K ≤ n →
    let x := (scaleLoad P.machine K M,m)
    Flat.Safe R (limit n a K M) x (powerCutoff n K M) ∧
      RunPrice hr D P price (6*(l+1)) K
        (Flat.assess R (h.calls hd hb) (limit n a K M) x)

theorem Metered.traced (hm : Metered price h hd hb) : TracedQueries price h hd hb := by
  intro m K hk x
  rw [h.oracle_eq,h.calls_eq]
  exact ⟨(hm.2 m K hk).1,hm.queries m hk⟩

theorem RawSlots.traced (hs : RawSlots hr a D price S label B O) :
    let n := Fintype.card V
    let u := Nat.clog 2 n
    ∃ (hb : B.Supplies O S)
        (P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D))
        (U : P.Engines) (hd : P.Priced U)
        (E : P.Devices (Nat.clog 2 D)) (h : P.Fitted S label E),
      Fintype.card (Work V a) = 2^((dispatchWidth a+938)*u) ∧
      (∀ x, (P.code x).Limited (2*D*n) ∧ (P.code x).Room (Nat.clog 2 D) A u r l (E x)) ∧
      TracedQueries price h hd hb := by
  obtain ⟨hb,P,U,hd,E,h,_,_,hl,hw,hm⟩ := hs
  exact ⟨hb,P,U,hd,E,h,hw,fun x => ⟨hl x,hm.1 x⟩,hm.traced⟩

omit [Fintype A] in
/-- Substitute any actual source-address cost, allowing a fixed price
even at zero-debit instructions. No independence between reply and
future runtime is required. -/
theorem TracedQueries.reprice (ht : TracedQueries price h hd hb)
    (f : Work V a → ℕ) {u v : ℕ}
    (hf : ∀ x, f x ≤ u*Flat.debit (h.oracle hd hb x)+v)
    (m : Scratch (Nat.clog 2 (Fintype.card V))) {K : ℕ} (hk : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let M := 2*D*n
    let z := Flat.reprice (h.oracle hd hb) f (limit n a K M) (scaleLoad P.machine K M,m)
    let t₀ := price (G.dist s t)
    z.map Prod.fst = (scaleRun P.machine K M).map Prod.fst ∧
      z.Bound ((u+5*v)*powerCutoff n K M + v*startup n a) ∧
      (G.dist s t ≤ K → z.Meets (Flat.OnTime (Printed G s t) t₀ (startup n a))
        (((u:ℝ)+5*v)*t₀+v*startup n a) (1/(n:ℝ)^a)) := by
  intro n M z t₀
  have hw := (ht m K hk).2
  let R := h.oracle hd hb
  let x := (scaleLoad P.machine K M,m)
  let k := limit n a K M
  have he : Flat.observe R k x = scaleRun P.machine K M :=
    (Flat.assess_send _ _ _ _).symm.trans hw.1
  refine ⟨(Flat.reprice_output R f k x).trans (congrArg (PMF.map Prod.fst) he),
    Flat.reprice_cap hf ?_,fun hK => Flat.reprice_meets hf ?_⟩
  · intro y hy
    rw [← Flat.assess_send R (h.calls hd hb) k x] at hy
    obtain ⟨q,hq,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨(hw.2.1 q hq).1,(hw.2.1 q hq).2.2.1⟩
  · rw [← Flat.assess_send R (h.calls hd hb) k x,Paid.meets_send_iff]
    exact (hw.2.2 hK).weaken (fun _ hy => hy.1) le_rfl le_rfl

omit [Fintype A] in
theorem TracedQueries.default (ht : TracedQueries price h hd hb)
    (m : Scratch (Nat.clog 2 (Fintype.card V))) :
    let n := Fintype.card V
    let M := 2*D*n
    let t₀ := price (G.dist s t)
    let law := Flat.assess (h.oracle hd hb) (h.calls hd hb) (limit n a (n-1) M)
      (scaleLoad P.machine (n-1) M,m)
    law.Meets (fun y => Flat.OnTime (Printed G s t) t₀ (startup n a) y.1 ∧
      (y.2:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*t₀) t₀ (1/(n:ℝ)^a) :=
  (ht m _ (Nat.sub_le _ _)).2.2.2 (default_distance hr)

end PathPrinting.Forest
