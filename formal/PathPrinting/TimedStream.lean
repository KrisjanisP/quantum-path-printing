module

public import PathPrinting.TimedDraw
public import PathPrinting.RequestDeadline
public import PathPrinting.DeskRecipe
public import PathPrinting.StreamModels

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

abbrev PairSlot (V : Type) [Fintype V] (a : ℕ) := CurrentPair (Fintype.card V) (a+2)

/-- The controller provides the stored state and the residual budget.
An output vertex or the next state is committed only on completion. -/
abbrev RequestProgram (V : Type) [Fintype V] (a : ℕ) :=
  StreamState V a → ℕ → Head V (PairSlot V a) (Option (Tick V (StreamState V a)))

namespace RequestProgram

def lower (r : RequestProgram V a) : Scribe.Timed (Instruction V (PairSlot V a)) V
    (StreamState V a) := fun x m => (r x m).lower

def run (r : RequestProgram V a) (K M : ℕ) :=
  Scribe.execute r.lower (streamFuel (Fintype.card V)) none (powerCutoff (Fintype.card V) K M)

structure Realizes (r : RequestProgram V a) (hr : G.Reachable s t) (c : V → ℕ) : Prop where
  fits : ∀ x m, (r x m).Fits m
  law : ∀ x m, (r.lower x m).law = (streamStep hr a c x).timeout m

variable {r : RequestProgram V a} {hr : G.Reachable s t} {c : V → ℕ}

theorem Realizes.within (h : r.Realizes hr c) (x : StreamState V a) (m : ℕ) :
    (r.lower x m).Within m := Head.within (h.fits x m)

theorem Realizes.run_eq (h : r.Realizes hr c) (K M : ℕ) :
    r.run K M = streamProgram hr a c K M :=
  Scribe.execute_eq h.law _ _ _

theorem Realizes.prefix (h : r.Realizes hr c) (k : ℕ) (x : StreamState V a) (m : ℕ) :
    Scribe.execute r.lower k x m = (streamStep hr a c).limited k x m :=
  Scribe.execute_eq h.law k x m

theorem Realizes.fields (h : r.Realizes hr c) {K M : ℕ}
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2)
    (x : StreamState V a) {m : ℕ} (hb : m ≤ powerCutoff (Fintype.card V) K M) :
    (r x m).Fields (2^(400*Nat.clog 2 (Fintype.card V))-1) := by
  have hw := powerCutoff_bits (by omega) hk hm
  exact Head.fields (h.fits x m) (by omega)

end RequestProgram

/-- The same family works at every cutoff, including zero and for every
malformed cell. This is existence for the fixed input, not uniformity. -/
theorem request_program (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) :
    ∃ r : RequestProgram V a, r.Realizes hr c := by
  choose code hc he using fun (x : StreamState V a) (m : ℕ) =>
    timed_head (PairSlot V a) (stream_recipe a c hr x) m
  exact ⟨code,hc,he⟩

end PathPrinting.Forest
