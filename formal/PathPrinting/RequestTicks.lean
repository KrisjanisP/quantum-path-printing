module

public import PathPrinting.StreamCredit
public import PathPrinting.PairTrace
public import PathPrinting.RequestPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.RequestProgram

open SimpleGraph Scribe
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}
  {r : RequestProgram V a} {hr : G.Reachable s t} {c : V → ℕ}
  {k m : ℕ} {x : StreamState V a} {z : Page V} {ls : List (List ℕ)}

theorem seed_count (l : Ledger r.lower k x m z ls) :
    ls.flatten.count 0 ≤ ls.length := by
  induction l with
  | empty => simp
  | abortStep _ hb => simpa using Head.one_seed hb
  | stop _ hb => simpa using Head.one_seed hb
  | more _ hb _ ih =>
    have h := Head.one_seed hb
    rw [List.flatten_cons,List.count_append,List.length_cons]
    omega

def Traced (r : RequestProgram V a) (K M : ℕ) (z : Page V) (ls : List (List ℕ)) :=
  Ledger r.lower (streamFuel (Fintype.card V)) none (powerCutoff (Fintype.card V) K M) z ls

theorem traced_iff (r : RequestProgram V a) (K M : ℕ) (z : Page V) :
    z ∈ (r.run K M).support ↔ ∃ ls, r.Traced K M z ls :=
  ⟨ledger_support,fun ⟨_,h⟩ => Ledger.support h⟩

/-- Every tick contributes a row even if it writes nothing or times out.
The only zero-price requests are pair draws. Positive entries are single
measurements, and reservations are included in the invoice only. -/
theorem Realizes.ticks (h : r.Realizes hr c) (l : Ledger r.lower k none m z ls) :
    ls.flatten.sum ≤ z.2 ∧
    (ls.flatten.filter (fun j => 0 < j)).length ≤ z.2 ∧
    z.2 ≤ m ∧ z.1.2.length ≤ ls.length ∧ ls.flatten.count 0 ≤ ls.length ∧
    ls.length ≤ min k (2*z.2 + 4*attempts (Fintype.card V) (a+2)+2) := by
  obtain ⟨hs,hp,hb,hw,hk⟩ := l.resources h.within
  obtain ⟨φ,ha,h₀⟩ := stream_credit hr a c
  have ht := l.ticks h.law ha
  exact ⟨hs,hp,hb,hw,seed_count l,le_min hk (by omega)⟩

/-- One unit per tick, written vertex and pair draw, plus the total
controlled-power prices of the measurements. This counts events only;
it makes no unit-cost assumption about their bit or circuit implementation. -/
def events (z : Page V) (ls : List (List ℕ)) :=
  ls.length + z.1.2.length + ls.flatten.count 0 + ls.flatten.sum

theorem Realizes.events_le (h : r.Realizes hr c) {K M : ℕ} (l : r.Traced K M z ls) :
    events z ls ≤ 7*z.2 + 12*attempts (Fintype.card V) (a+2) + 6 := by
  obtain ⟨_,_,_,_,_,_⟩ := h.ticks l
  unfold events
  omega

end PathPrinting.Forest.RequestProgram
