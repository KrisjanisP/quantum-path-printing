module

public import PathPrinting.ScanPool

@[expose] public section
noncomputable section

namespace PathPrinting.Dialogue

/-- A transition either returns a result or waits for one reply. -/
inductive Instruction {Ω : Type} (q : Menu Ω) (A S : Type) where
  | halt (a : A)
  | ask (i : q.Index) (next : q.Answer i → S)

variable {Ω A I S : Type} {q : Menu Ω}

/-- Observe at most the given number of instructions along each reply path.
The fallback is used only when no instruction can be read with the remaining fuel. -/
def Instruction.unroll (step : S → Instruction q A S) (fallback : Dialogue q A) :
    ℕ → S → Dialogue q A
  | 0, _ => fallback
  | n+1, s => match step s with
    | .halt a => .stop a
    | .ask i next => .ask i (fun x => unroll step fallback n (next x))

variable {F : ∀ i, Finset (q.Answer i)} {U : Finset (Dialogue q A)}

/-- Only pool members whose continuations also fit are used as states. -/
def PoolState (F : ∀ i, Finset (q.Answer i)) (U : Finset (Dialogue q A)) :=
  {d : Dialogue q A // FitsPool F U d}

def poolEmbedding (F : ∀ i, Finset (q.Answer i)) (U : Finset (Dialogue q A)) :
    PoolState F U ↪ ↥U where
  toFun s := ⟨s.val, by
    rcases s with ⟨d, h⟩
    cases d with
    | stop => exact h
    | ask => exact h.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun s : ↥U => s.val) h)

private theorem mem_of_fitsPool {d : Dialogue q A} (h : FitsPool F U d) : d ∈ U :=
  (poolEmbedding F U ⟨d, h⟩).property

instance poolStateFintype : Fintype (PoolState F U) :=
  Fintype.ofInjective (poolEmbedding F U) (poolEmbedding F U).injective

theorem poolState_card : Fintype.card (PoolState F U) ≤ U.card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_le_of_injective (poolEmbedding F U) (poolEmbedding F U).injective

def poolStep (hfull : ∀ i x, x ∈ F i) : PoolState F U → Instruction q A (PoolState F U)
  | ⟨.stop a, _⟩ => .halt a
  | ⟨.ask i k, h⟩ => .ask i (fun x => ⟨k x, h.2 x (hfull i x)⟩)

private def poolRank (F : ∀ i, Finset (q.Answer i)) : Dialogue q A → ℕ
  | .stop _ => 0
  | .ask i k => (F i).sup (fun x => poolRank F (k x)) + 1

private def rankPrefix (F : ∀ i, Finset (q.Answer i)) (U : Finset (Dialogue q A))
    (d : Dialogue q A) : Finset (Dialogue q A) :=
  U.filter (fun z => poolRank F z ≤ poolRank F d)

private theorem rankPrefix_pos {d : Dialogue q A} (h : FitsPool F U d) :
    0 < (rankPrefix F U d).card :=
  Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨mem_of_fitsPool h, le_rfl⟩⟩

private theorem rankPrefix_child_lt (hfull : ∀ i x, x ∈ F i) {i : q.Index}
    {k : q.Answer i → Dialogue q A} (h : FitsPool F U (.ask i k)) (x : q.Answer i) :
    (rankPrefix F U (k x)).card < (rankPrefix F U (.ask i k)).card := by
  have hr : poolRank F (k x) < poolRank F (.ask i k) := by
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun b => poolRank F (k b)) (hfull i x))
  apply Finset.card_lt_card
  have hsub : rankPrefix F U (k x) ⊆ rankPrefix F U (.ask i k) := by
    intro z hz
    obtain ⟨hzU, hzr⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzU, hzr.trans hr.le⟩
  exact (Finset.ssubset_iff_of_subset hsub).mpr
    ⟨.ask i k, Finset.mem_filter.mpr ⟨mem_of_fitsPool h, le_rfl⟩,
      fun hz => (not_le_of_gt hr) (Finset.mem_filter.mp hz).2⟩

private theorem pool_unroll_prefix (hfull : ∀ i x, x ∈ F i) (fallback : Dialogue q A)
    (d : Dialogue q A) (h : FitsPool F U d) (fuel : ℕ)
    (hfuel : (rankPrefix F U d).card ≤ fuel) :
    Instruction.unroll (poolStep hfull) fallback fuel (⟨d, h⟩ : PoolState F U) = d := by
  induction d generalizing fuel with
  | stop a =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ ((rankPrefix_pos h).trans_le hfuel)).elim
    | succ n => rfl
  | ask i k ih =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ ((rankPrefix_pos h).trans_le hfuel)).elim
    | succ n =>
      change Dialogue.ask i (fun x => Instruction.unroll (poolStep hfull) fallback n
        (⟨k x, h.2 x (hfull i x)⟩ : PoolState F U)) = Dialogue.ask i k
      congr 1
      funext x
      exact ih x (h.2 x (hfull i x)) n
        (Nat.le_of_lt_succ ((rankPrefix_child_lt hfull h x).trans_le hfuel))

/-- The observer recovers each state dialogue in any fuel at least the pool size. -/
theorem pool_unroll (hfull : ∀ i x, x ∈ F i) (fallback : Dialogue q A)
    (s : PoolState F U) {N : ℕ} (hN : U.card ≤ N) :
    Instruction.unroll (poolStep hfull) fallback N s = s.val := by
  exact pool_unroll_prefix hfull fallback s.val s.property N
    ((Finset.card_filter_le _ _).trans hN)

/-- One finite transition system serves every start in a shared pool. -/
theorem fitsPool_family_machine {t : I → Dialogue q A} {N : ℕ} (hU : U.card ≤ N)
    (h : ∀ i, FitsPool F U (t i)) (hfull : ∀ i x, x ∈ F i) :
    ∃ (State : Type) (states : Fintype State), @Fintype.card State states ≤ N ∧
      ∃ (step : State → Instruction q A State) (start : I → State),
        ∀ (fallback : Dialogue q A) i, Instruction.unroll step fallback N (start i) = t i := by
  exact ⟨PoolState F U, poolStateFintype, poolState_card.trans hU, poolStep hfull,
    fun i => ⟨t i, h i⟩, fun fallback i => pool_unroll hfull fallback ⟨t i, h i⟩ hU⟩

/-- A dialogue with `FitsSize` bound `N` has a machine of at most `N` states
whose `N`-tick unfolding is exactly that dialogue, independently of the fallback. -/
theorem FitsSize.machine {t : Dialogue q A} {N : ℕ}
    (h : FitsSize F t N) (hfull : ∀ i x, x ∈ F i) :
    ∃ (State : Type) (states : Fintype State), @Fintype.card State states ≤ N ∧
      ∃ (step : State → Instruction q A State) (start : State),
        ∀ fallback : Dialogue q A, Instruction.unroll step fallback N start = t := by
  obtain ⟨U, hU, ht⟩ := h
  exact ⟨PoolState F U, poolStateFintype, poolState_card.trans hU, poolStep hfull,
    ⟨t, ht⟩, fun fallback => pool_unroll hfull fallback ⟨t, ht⟩ hU⟩

end PathPrinting.Dialogue
