module

public import PathPrinting.SeedIssue

@[expose] public section
noncomputable section
namespace PathPrinting.Flat
open Scribe
variable {P : Pricing} {V S : Type}

def writes : FlatOp P V S → ℕ
  | .go (some _) _ _ => 1
  | _ => 0

theorem assess_writes (r : Flat P V S) (k : ℕ) (x : S) :
    ∀ z ∈ (assess r (fun x => writes (r x)) k x).support,
      z.1.2 = z.1.1.1.2.length := by
  induction k generalizing x with
  | zero => simp [assess, Paid.ret]
  | succ k ih =>
    intro z hz
    cases he : r x with
    | halt b w =>
      simp only [assess, he, PMF.mem_support_pure_iff] at hz
      subst z
      simp [writes]
    | go v w y =>
      simp only [assess, he] at hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      have h := ih y q hq
      cases v <;> simp only [writes, keep, Option.toList_none, Option.toList_some,
        List.nil_append, List.cons_append, List.length_cons] <;> omega
    | ask p w ok next =>
      simp only [assess, he, Paid.send, Paid.seq, ticket, PMF.bind_map,
        PMF.map_bind] at hz
      obtain ⟨i, hi, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      simp only [Function.comp_apply] at hq
      obtain ⟨q', hq', hq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      subst q
      simpa [he, writes] using ih (next i) q' hq'

theorem assess_steps (r : Flat P V S) (k : ℕ) (x : S) :
    ∀ z ∈ (assess r (fun _ => 1) k x).support, z.1.2 = z.1.1.2 := by
  induction k generalizing x with
  | zero => simp [assess, Paid.ret]
  | succ k ih =>
    intro z hz
    cases he : r x with
    | halt b w =>
      simp only [assess, he, PMF.mem_support_pure_iff] at hz
      subst z
      rfl
    | go v w y =>
      simp only [assess, he] at hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      have h := ih y q hq
      simp only
      omega
    | ask p w ok next =>
      simp only [assess, he, Paid.send, Paid.seq, ticket, PMF.bind_map,
        PMF.map_bind] at hz
      obtain ⟨i, hi, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨q, hq, hz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      subst z
      simp only [Function.comp_apply] at hq
      obtain ⟨q', hq', hq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      subst q
      have h := ih (next i) q' hq'
      simp only
      omega
end PathPrinting.Flat

namespace PathPrinting.Forest
open Physical
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a D r l : ℕ}
  {hr : G.Reachable s t}
  {P : ClockProgram (Classical.choice hr) a (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}
  {h : P.Fitted S label E} {hd : P.Priced U} {hb : B.Supplies O S}

namespace ClockCommand
variable {p : G.Walk s t} {c : V → ℕ} {T : Option ℕ} {X : Type}

theorem instrument_writes (hb : B.Supplies O S)
    (q : ClockCommand p a c T X) (d : q.Engine) (hd : q.Priced _ d)
    (b : q.ModuleAt _) (h : q.Installed S label b) (m : Scratch _) :
    Flat.writes (q.instrument label hb d hd b h m).1 = q.writeCount := by
  cases q with
  | go v w x => cases v <;> rfl
  | _ => rfl
end ClockCommand

theorem ClockProgram.Fitted.writes_eq (y : Work V a) :
    Flat.writes (h.oracle hd hb y) = (P.code y.1).writeCount :=
  (P.code y.1).instrument_writes hb _ (hd y.1) _ (h y.1) y.2

end PathPrinting.Forest
