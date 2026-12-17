module

public import PathPrinting.SharedProgram
public import PathPrinting.VerifierBank
public import PathPrinting.ContestRead

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

/-- A deterministic lookup of the base table, with a local filter of its reply. -/
structure Channel (P : Inventory) {V I : Type} (read : Fetch V I) where
  base : Fetch V I
  issue : ∀ x i, P.Item (Option V) (PMF.pure (base x i)) 1
  post : V → I → Option V → Option V
  agree : ∀ x i, post x i (base x i) = read x i

namespace Channel
open Paid

variable {V I S : Type} [DecidableEq V] {P : Inventory} {j k n : ℕ} {read : Fetch V I}

/-- Use one unit of the existing verifier fee for the lookup. Only its
filtered reply, not the reference table, enters the bank update. -/
def check (c : Channel P read) (fee : ℕ) (hk : 0 < k) (hf : 0 < fee)
    (e f : Sym2 V) (bank : Verifier.Bank V n) (a : Arrow V I) :
    Job P j k 0 (PMF.pure (Verifier.accept read e f bank a,fee)) :=
  ⟨.gap (k*fee-1) (.ask _ 1 (c.issue a.src a.slot) fun y =>
    .done (Verifier.accept (fun _ _ => c.post a.src a.slot y) e f bank a)), by
    have h : k*fee-1+1 = k*fee := Nat.sub_add_cancel (Nat.mul_pos hk hf)
    simp only [Blueprint.erase, Timetable.flat, Recipe.law, ticket, seq, ret,
      PMF.pure_bind, PMF.pure_map, Nat.add_zero, Nat.zero_add, h]
    rcases bank with _ | ⟨u,i,l,r⟩
    · rfl
    · simp only [Verifier.accept, c.agree]⟩

/-- Halt and empty ticks do not query. Every emission queries even when
the bank has already rejected the prefix. -/
def bill (c : Channel P read) (fee : ℕ) (hk : 0 < k) (hf : 0 < fee)
    (e f : Sym2 V) (z : Tick (Arrow V I) S) (bank : Verifier.Bank V n) :
    Job P j k 0 (match z with
      | .inr (some a,_) => PMF.pure ((z,Verifier.accept read e f bank a),fee)
      | _ => Paid.ret (z,bank)) := by
  rcases z with b | ⟨_ | a,s⟩
  · exact Job.pure _
  · exact Job.pure _
  · exact ((c.check fee hk hf e f bank a).map
      (fun bank' => (.inr (some a,s),bank'))).same (by simp [send, PMF.pure_map])

end Channel
end PathPrinting.Electrical
