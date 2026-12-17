module

public import PathPrinting.StopDesk
public import PathPrinting.StopPrint

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}

def overScale (K : ℕ) : StreamState V a → Bool :=
  Scribe.vetoPhase (fun i : ScaleSlot (Fintype.card V) => decide (8*K < i.val))

theorem overScale_iff (K : ℕ) (i : ScaleSlot (Fintype.card V)) (d : Desk V i.val (a+2)) :
    overScale (V := V) (a := a) K (some ⟨i,d⟩) = true ↔ 8*K < i.val :=
  decide_eq_true_iff

def stopped (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ) (K M : ℕ) :=
  let n := Fintype.card V
  (Scribe.veto (overScale K) (streamStep hr a c)).limited
    (streamFuel n) none (powerCutoff n K M)

/-- Reject the actual scale reading at strict excess, keeping the scan
invoice. The rejection does not sample a root or a seed pair. -/
theorem stop_writer (p : G.Walk s t) (a K : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    (Scribe.veto (overScale K) (writerStep p a c f e g)).run (streamFuel n) none =
      (scaleCall G s t c n (2*n^2) (1/(n:ℝ)^(a+2))).seq (fun T =>
        if 8*K < T then Paid.ret (false,[])
        else (liveScale p T (a+2) c f e g).send Scribe.Retry.done) := by
  intro n
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  erw [overScale,writerStep,streamFuel,Scribe.veto_branch,Paid.seq_send]
  apply Paid.seq_congr
  intro T i hi
  have ht := (Terminal.scaleCall_range G s t c hn _ hi).2
  have he := scaleSlot_val n hn T ht (Terminal.scaleCall_dyadic G s t c _ hi)
  simp only [decide_eq_true_eq]
  erw [desk_run p (scaleSlot n hn T).val (a+2) c f e g (he.le.trans ht) (by omega),he]

theorem stop_completed (p : G.Walk s t) (a K : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    ((Scribe.veto (overScale K) (writerStep p a c f e g)).run (streamFuel n) none).send
      completed =
      (scaleCall G s t c n (2*n^2) (1/(n:ℝ)^(a+2))).seq (fun T =>
        if 8*K < T then Paid.ret [] else liveScale p T (a+2) c f e g) := by
  intro n
  rw [stop_writer p a K c f e g ha,Paid.send_seq]
  apply Paid.seq_congr
  intro T _ _
  split
  · rw [Paid.send_ret]; rfl
  · rw [Paid.send_send]
    exact Paid.send_id _

end PathPrinting.Forest
