module

public import PathPrinting.ArborPort
public import PathPrinting.ProbeWidth
public import PathPrinting.ArborNumerals

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

open Terminal

variable {V : Type} [Fintype V] (b : Setup V) (G : SimpleGraph V) (c : V → ℕ)

def scaleWith (a n : ℕ) : Micro b c a ℕ :=
  let N := Fintype.card V
  let J := terminalIndex N
  (Terminal.scaleScan N J n).expand reserve
    (fun i : Scales N × Schedule.Index J => (issue (.scale i.1 i.2 : Op b c a)).ballot n)
    (probeSlack J n _)

def scaleScanOp (a : ℕ) : Micro b c a ℕ :=
  let N := Fintype.card V
  scaleWith b c a (terminalCount (scaleCap N+1) (terminalIndex N) (N^a))

def rootWith {a : ℕ} (T : ℕ) (z : Symbol V a) (n : ℕ) : Micro b c a Bool :=
  let J := terminalIndex (Fintype.card V)
  ((Terminal.rootScan J n).expand reserve
    (fun i : Fin 1 × Schedule.Index J => (issue (.root T z i.2 : Op b c a)).ballot n)
    (probeSlack J n _)).post (fun v => v 0)

def rootScanOp {a : ℕ} (T : ℕ) (z : Symbol V a) : Micro b c a Bool :=
  let N := Fintype.card V
  rootWith b c T z (terminalCount 1 (terminalIndex N) (N^(a+2)))

private theorem serveProbeScan {I A : Type} [Fintype I] {a : ℕ}
    (H : I → SimpleGraph V) (h : I → ℕ) (J n : ℕ)
    (r : Dialogue (menu I J n) A) (f : Matrix I J → A × ℕ)
    (ho : r.Once (fun _ => True))
    (he : ∀ e, (r.eval e, r.fee (probeSlack J n I) e) = f e)
    (read : ∀ i, Micro b c a ((menu I J n).Answer i))
    (hr : ∀ i, (read i).serve (pay G) =
      ticket (probeDraw H b.s b.t c h J n i) ((menu I J n).price i)) :
    (r.expand reserve read (probeSlack J n I)).serve (pay G) =
      probeCall H b.s b.t c h J n f := by
  let d := probeDraw H b.s b.t c h J n
  let ok := probeAllowed H b.s b.t c h J n
  refine (Dialogue.serve_expand (pay G) reserve read _ d ok (reserve_eq G) hr r).trans ?_
  have hl := ho.paying_law_of_eq (fun i => (probeFresh H b.s b.t c h J n i).1)
    (probeSlack J n I) d ok (fun i => (probeFresh H b.s b.t c h J n i).2)
  refine hl.trans ?_
  simp only [he]
  rfl

theorem scaleScan_eq (a : ℕ) :
    (scaleScanOp b c a).serve (pay G) = respond b G c (.scale : Call V a) := by
  let N := Fintype.card V
  let J := terminalIndex N
  let n := trials (Scales N) J (1/(N:ℝ)^a)
  let H := fun _ : Scales N => G
  have hn : terminalCount (scaleCap N+1) J (N^a) = n := by
    simpa only [Scales,Fintype.card_fin] using terminal_count (Scales N) J N a
  change (scaleWith b c a (terminalCount (scaleCap N+1) J (N^a))).serve _ = _
  rw [hn,scaleWith]
  refine serveProbeScan b G c H dyadic J n _ _ (scaleScan_once N J n)
    (scaleScan_spec N J n) _ ?_
  intro i
  refine Dialogue.serve_ballot (pay G) (issue (.scale i.1 i.2 : Op b c a)) n
    (p := probeMean H b.s b.t c dyadic J i) (hp := probeRange H b.s b.t c dyadic J i) ?_
  rw [issue_eq]
  rfl

theorem rootScan_eq {a : ℕ} (T : ℕ) (z : Symbol V a) :
    (rootScanOp b c T z).serve (pay G) = respond b G c (.root T z) := by
  let N := Fintype.card V
  let J := terminalIndex N
  let n := trials (Fin 1) J (1/(N:ℝ)^(a+2))
  let H := fun _ : Fin 1 => roots b G T z
  have hn : terminalCount 1 J (N^(a+2)) = n := by
    simpa only [Fintype.card_fin] using terminal_count (Fin 1) J N (a+2)
  change (rootWith b c T z (terminalCount 1 J (N^(a+2)))).serve _ = _
  rw [hn,rootWith]
  rw [Dialogue.serve_post]
  apply congrArg (fun p : Paid (Fin 1 → Bool) => p.send (fun v => v 0))
  refine serveProbeScan b G c H (fun _ => T) J n _ _ (rootScan_once J n)
    (rootScan_spec J n) _ ?_
  intro i
  refine Dialogue.serve_ballot (pay G) (issue (.root T z i.2 : Op b c a)) n
    (p := probeMean H b.s b.t c (fun _ => T) J i)
    (hp := probeRange H b.s b.t c (fun _ => T) J i) ?_
  rw [issue_eq]
  rfl

end PathPrinting.Forest.Arbor
