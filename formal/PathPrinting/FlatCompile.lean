module

public import PathPrinting.FlatRegister

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a K M : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}

def loadBudget (n K M : ℕ) : Fin (fullBudget n+1) :=
  ⟨min (powerCutoff n K M) (fullBudget n),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem loadBudget_val {n : ℕ} (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    (loadBudget n K M).val = powerCutoff n K M :=
  min_eq_left (cutoff_full hk hm)

/-- Every budget including zero is served by one table on bit vectors.
The tick fuel in `limited` is inside the machine; `Flat.Implements`
quantifies separately over the simulation fuel for single instructions. -/
def Compiled (R : PrintMachine V a) (hr : G.Reachable s t) (c : V → ℕ) :=
  let n := Fintype.card V
  ∀ m : Fin (fullBudget n+1),
    Flat.Implements R.next (R.load m)
      ((streamStep hr a c).limited (streamFuel n) none m.val) m.val (startup n a)

theorem Dispatch.Realizes.compiled (h : r.Realizes hr c)
    (hu : 20 ≤ Nat.clog 2 (Fintype.card V))
    (e : Dispatch.Live V a (Fintype.card V) (2*(Fintype.card V)^2) ↪ Store V a) :
    Compiled (r.compile e) hr c := by
  intro m
  have hm : m.val < budgetRange V :=
    (Nat.le_of_lt_succ m.isLt).trans_lt (powerCutoff_bits hu le_rfl le_rfl)
  have he := h.encoded (streamFuel (Fintype.card V)) m hm e
  rw [h.prefix _ _ hm] at he
  exact he

theorem flat_machine (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (hn : 2 ≤ Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ R : PrintMachine V a, Compiled R hr c := by
  obtain ⟨r,h⟩ := dispatcher hr a c hn ha
  obtain ⟨e⟩ := Dispatch.live_bits (Classical.choice hr) a _ _ ha le_rfl le_rfl
  exact ⟨r.compile e,h.compiled (by omega) e⟩

variable {R : PrintMachine V a}

def loaded (R : PrintMachine V a) (K M : ℕ) :=
  R.load (loadBudget (Fintype.card V) K M)

def limit (n a K M : ℕ) := 5 * powerCutoff n K M + startup n a

def execute (R : PrintMachine V a) (K M : ℕ) :=
  Flat.run R.next (limit (Fintype.card V) a K M) (loaded R K M)

theorem Compiled.implements (h : Compiled R hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    let n := Fintype.card V
    Flat.Implements R.next (loaded R K M) (streamProgram hr a c K M)
      (powerCutoff n K M) (startup n a) := by
  have he := h (loadBudget (Fintype.card V) K M)
  rw [loadBudget_val hk hm] at he
  exact he

theorem Compiled.execute_eq (h : Compiled R hr c)
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    execute R K M = streamProgram hr a c K M :=
  ((h.implements hk hm).run_eq _ le_rfl).2

end PathPrinting.Forest
