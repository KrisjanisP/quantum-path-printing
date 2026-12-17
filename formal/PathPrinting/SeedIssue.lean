module

public import PathPrinting.ScriptBudget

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

namespace ClockCommand
variable {p : G.Walk s t} {c : V → ℕ} {T : Option ℕ} {X : Type}

def drawCount : ClockCommand p a c T X → ℕ
  | .seed _ => 1
  | _ => 0

def drawBits (q : ClockCommand p a c T X) := pairWidth (Fintype.card V) a * q.drawCount

def writeCount : ClockCommand p a c T X → ℕ
  | .go (some _) _ _ => 1
  | _ => 0
end ClockCommand

def ClockProgram.Fitted.mixed (h : P.Fitted S label E) (hd : P.Priced U)
    (hb : B.Supplies O S) (Q : Tariff) (y : Work V a) :=
  h.bill hd hb Q y + (P.code y.1).drawBits + (P.code y.1).writeCount + 1

theorem pairTicket_exact (n a : ℕ) : ∀ z ∈ (pairTicket n a).support, z.2 = pairWidth n a := by
  intro z hz
  rw [pairTicket_eq, ticket] at hz
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  rfl

theorem ClockProgram.Fitted.bill_le (h : P.Fitted S label E) (hd : P.Priced U)
    (hb : B.Supplies O S) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2)
    (Q : Tariff) (y : Work V a) :
    h.bill hd hb Q y ≤ Q.rate (Nat.clog 2 (Fintype.card V)) l *
      Flat.debit (h.oracle hd hb y) := by
  have ht := (h.threads hd hb Q) y.1 y.2
  rw [h.oracle_eq, (h.threads hd hb Q).debit_eq]
  rw [Prod.mk.eta] at ht
  rw [ht.1]
  exact h.charge_le hd ha hc Q l y.1

theorem TracedQueries.mixed (ht : TracedQueries price h hd hb)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2)
    (Q : Tariff) (m : Scratch (Nat.clog 2 (Fintype.card V)))
    {K : ℕ} (hk : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let M := 2*D*n
    let u := Q.rate (Nat.clog 2 n) l
    let v := pairWidth n a + 2
    let z := Flat.reprice (h.oracle hd hb) (h.mixed hd hb Q) (limit n a K M) (scaleLoad P.machine K M,m)
    let t₀ := price (G.dist s t)
    z.map Prod.fst = (scaleRun P.machine K M).map Prod.fst ∧
      z.Bound ((u+5*v)*powerCutoff n K M + v*startup n a) ∧
      (G.dist s t ≤ K → z.Meets (Flat.OnTime (Printed G s t) t₀ (startup n a))
        (((u:ℝ)+5*v)*t₀+v*startup n a) (1/(n:ℝ)^a)) := by
  apply ht.reprice (h.mixed hd hb Q) (u := Q.rate (Nat.clog 2 (Fintype.card V)) l)
    (v := pairWidth (Fintype.card V) a + 2) ?_ m hk
  intro y
  have hbill := h.bill_le hd hb ha hc Q y
  unfold ClockProgram.Fitted.mixed
  cases hcode : P.code y.1 with
  | go v w x => cases v <;> simp_all [ClockCommand.drawBits, ClockCommand.drawCount, ClockCommand.writeCount] <;> omega
  | _ => simp_all [ClockCommand.drawBits, ClockCommand.drawCount, ClockCommand.writeCount]; omega

end PathPrinting.Forest
