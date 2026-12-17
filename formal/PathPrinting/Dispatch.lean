module

public import PathPrinting.NarrowStream
public import PathPrinting.DispatchSpace
public import PathPrinting.LaunchLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

def budgetRange (V : Type) [Fintype V] := 2^(400*Nat.clog 2 (Fintype.card V))

def balance (V : Type) [Fintype V] (m : ℕ) : Fin (budgetRange V) :=
  if h : m < budgetRange V then ⟨m,h⟩ else ⟨0,by unfold budgetRange; positivity⟩

abbrev ChoiceAt (x : StreamState V a) := Token (PairSlot V a) (streamDraw x)

abbrev TickPlan (V : Type) [Fintype V] (a : ℕ) :=
  Plan (Pulse V) (Option (Tick V (StreamState V a))) (dispatchBits (Fintype.card V) a)

/-- The saved state, incoming budget, and current draw select the
table. No write history or earlier replies index this function. -/
structure Dispatch (V : Type) [Fintype V] (a : ℕ) where
  table : (x : StreamState V a) → Fin (budgetRange V) → ChoiceAt x → TickPlan V a

namespace Dispatch

variable (r : Dispatch V a)

/-- The conditional laws are fixed before the entry budget is selected. -/
def Realizes (hr : G.Reachable s t) (c : V → ℕ) : Prop :=
  ∀ x, ∃ f : ChoiceAt x → Paid (Tick V (StreamState V a)),
    streamStep hr a c x = launch (streamDraw x) f ∧
      ∀ m : Fin (budgetRange V), ∀ z, (r.table x m z).Fast ((f z).timeout m.val) m.val

def issue (x : StreamState V a) (m k : ℕ) :=
  launch (streamDraw x) (A := PairSlot V a) fun z =>
    let M := r.table x (balance V m) z
    M.execute k M.init

def step (x : StreamState V a) (m : ℕ) :=
  (r.issue x m (m+1)).send Option.join

variable {r} {hr : G.Reachable s t} {c : V → ℕ}

theorem Realizes.at_budget (h : r.Realizes hr c) (x : StreamState V a)
    {m : ℕ} (hm : m < budgetRange V) :
    ∃ f : ChoiceAt x → Paid (Tick V (StreamState V a)),
      streamStep hr a c x = launch (streamDraw x) f ∧
        ∀ z, (r.table x (balance V m) z).Fast ((f z).timeout m) m := by
  obtain ⟨f,he,hf⟩ := h x
  exact ⟨f,he,by rw [balance,dite_eq_left hm]; exact hf ⟨m,hm⟩⟩

/-- The simulation always returns `some`, including `some none`
for a declared deadline abort. The result includes the exact price. -/
theorem Realizes.issue (h : r.Realizes hr c) (x : StreamState V a)
    {m k : ℕ} (hm : m < budgetRange V) (hk : m < k) :
    r.issue x m k = ((streamStep hr a c x).timeout m).send some := by
  obtain ⟨f,he,hf⟩ := h.at_budget x hm
  rw [he,launch_timeout,launch_send]
  exact congrArg (launch (A := PairSlot V a) (streamDraw x))
    (funext fun z => (hf z k hk).2.2)

theorem Realizes.step (h : r.Realizes hr c) (x : StreamState V a)
    (m : ℕ) (hm : m < budgetRange V) :
    r.step x m = (streamStep hr a c x).timeout m := by
  rw [Dispatch.step,h.issue x hm (Nat.lt_succ_self _),Paid.send_send]
  exact PMF.map_id _

end Dispatch

/-- One finite family for all scales, live pairs, cell contents and
entry budgets in the window. No forest or measurement validity premise. -/
theorem dispatcher (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (hn : 2 ≤ Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ r : Dispatch V a, r.Realizes hr c := by
  have h := fun x => stream_narrow a c hr hn ha x
  unfold NarrowHead at h
  choose f hf he using h
  have hp (x : StreamState V a) (m : Fin (budgetRange V)) (z : ChoiceAt x) :
      ∃ M : TickPlan V a, M.Fast ((f x z).timeout m.val) m.val := by
    have hw := (hf x z).machine (by omega) (Nat.le_pow_clog (by decide) _) m.isLt
    rw [show a+11002+802 = a+11804 by omega] at hw
    exact hw
  choose table ht using hp
  exact ⟨⟨table⟩,fun x => ⟨f x,he x,ht x⟩⟩

end PathPrinting.Forest
