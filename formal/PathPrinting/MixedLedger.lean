module

public import PathPrinting.DrawLedger

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Flat.tally_support {V S C : Type} [AddMonoid C] {P : Pricing}
    {r : Flat P V S} {f : S → C} {k : ℕ} {x : S}
    {z : (((Option Bool × List V) × ℕ) × C) × ℕ} (hz : z ∈ (tally r f k x).support)
    (g : C → ℕ) (h0 : g 0 = 0) (hadd : ∀ a b, g (a+b) = g a + g b) :
    ((z.1.1,g z.1.2),z.2) ∈ (assess r (g ∘ f) k x).support := by
  rw [← tally_project r f g h0 hadd]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩

namespace Forest
open Physical

/-- Script counters, device tariff, tape pairs, writes and issued instructions.
All five observations come from the same adaptive execution. -/
abbrev Charges := Reader.Counts × ℕ × ℕ × ℕ × ℕ

namespace Charges

def total (b : ℕ) (x : Charges) :=
  x.2.1 + b*x.2.2.1 + x.2.2.2.1 + x.2.2.2.2

theorem total_add (b : ℕ) (x y : Charges) : total b (x+y) = total b x + total b y := by
  simp only [total,Prod.fst_add,Prod.snd_add]
  ring

structure Accounted (l u w : ℕ) (x : Charges) : Prop where
  inventory : Reader.Inventory l w x.1
  tariff : x.2.1 ≤ u*w
  exclusive : x.2.2.1 + x.2.2.2.1 ≤ x.2.2.2.2

variable {l u w v : ℕ} {x y : Charges}

theorem Accounted.zero (l u : ℕ) : Accounted l u 0 0 :=
  ⟨.zero l _,Nat.zero_le _,le_rfl⟩

theorem Accounted.add (a : Accounted l u w x) (b : Accounted l u v y) :
    Accounted l u (w+v) (x+y) := by
  refine ⟨a.inventory.add b.inventory,?_,?_⟩
  · rw [Nat.mul_add]
    exact Nat.add_le_add a.tariff b.tariff
  · simp only [Prod.fst_add,Prod.snd_add]
    have := a.exclusive
    have := b.exclusive
    omega

theorem Accounted.bound (h : Accounted l u w x) (b : ℕ) :
    total b x ≤ u*w + (b+2)*x.2.2.2.2 := by
  have he := h.exclusive
  have ht := h.tariff
  have hb := Nat.mul_le_mul_left b (show x.2.2.1 ≤ x.2.2.2.2 by omega)
  unfold total
  rw [Nat.add_mul]
  omega

end Charges

variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t} {price : ℕ → ℝ}
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}

namespace ClockProgram.Fitted
variable (h : P.Fitted S label E) (hd : P.Priced U) (hb : B.Supplies O S)
  (Q : Tariff)

def charges (y : Work V a) : Charges :=
  (h.counts hd hb y, h.bill hd hb Q y, (P.code y.1).drawCount,
    Flat.writes (h.oracle hd hb y), 1)

def ledger (k : ℕ) (x : Work V a) :=
  Flat.tally (h.oracle hd hb) (h.charges hd hb Q) k x

theorem ledger_calls (k : ℕ) (x : Work V a) :
    (h.ledger hd hb Q k x).send (fun z => (z.1,z.2.1.1)) =
      Flat.assess (h.oracle hd hb) (h.calls hd hb) k x :=
  Flat.tally_project _ (h.charges hd hb Q) (fun c => c.1.1) rfl (fun _ _ => rfl) _ _

theorem ledger_total (k : ℕ) (x : Work V a) :
    (h.ledger hd hb Q k x).send (fun z => (z.1,Charges.total (pairWidth (Fintype.card V) a) z.2)) =
      Flat.assess (h.oracle hd hb) (h.mixed hd hb Q) k x := by
  rw [ledger,Flat.tally_project _ _ _ (by simp [Charges.total]) (Charges.total_add _)]
  congr 1
  funext y
  simp only [Function.comp_apply,charges,Charges.total,writes_eq,mixed,ClockCommand.drawBits]

theorem ledger_support (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2)
    (k : ℕ) (x : Work V a) :
    ∀ z ∈ (h.ledger hd hb Q k x).support,
      Charges.Accounted l (Q.rate (Nat.clog 2 (Fintype.card V)) l) z.2 z.1.2 ∧
      z.1.2.2.2.2.1 = z.1.1.1.2.length ∧ z.1.2.2.2.2.2 = z.1.1.2 := by
  intro z hz
  unfold ledger at hz
  refine ⟨Flat.tally_closed (R := Charges.Accounted l (Q.rate (Nat.clog 2 (Fintype.card V)) l))
    (.zero _ _) (fun _ _ _ _ => .add) ?_ k x z hz,?_,?_⟩
  · intro y
    refine ⟨h.inventory hd hb y,h.bill_le hd hb ha hc Q y,?_⟩
    change (P.code y.1).drawCount + Flat.writes (h.oracle hd hb y) ≤ 1
    rw [writes_eq]
    cases P.code y.1 with
    | go v _ _ => cases v <;> simp [ClockCommand.drawCount,ClockCommand.writeCount]
    | _ => simp [ClockCommand.drawCount,ClockCommand.writeCount]
  · exact Flat.assess_writes (h.oracle hd hb) k x _
      (Flat.tally_support hz (fun c => c.2.2.2.1) rfl (fun _ _ => rfl))
  · exact Flat.assess_steps (h.oracle hd hb) k x _
      (Flat.tally_support hz (fun c => c.2.2.2.2) rfl (fun _ _ => rfl))

end ClockProgram.Fitted
end Forest
end PathPrinting
