module

public import PathPrinting.ArborPolls

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open Dialogue Schedule

variable {I : Type} (J n : ℕ)

def countCalBit (i : I) (j : Fin (J+1)) : Dialogue (counts I J n).menu Bool :=
  .get _ (i,j,false) (fun h : Fin (n+1) => Arbor.calBitCounts n h.val)

def countReadAt (i : I) (accept : ℕ → ℕ → Bool) : Dialogue (counts I J n).menu Bool :=
  (through (countCalBit J n i) (List.finRange (J+1))).bind fun o => match o with
    | none => .stop false
    | some j => .get _ (i,j,true) (fun h : Fin (n+1) => accept n h.val)

def countScaleScan (K J n : ℕ) : Dialogue (counts (Scales K) J n).menu ℕ :=
  (through (fun i => countReadAt J n i Arbor.halfBitCounts)
    (List.finRange (scaleCap K+1))).bind
      fun o => .stop (2 * 2^(o.getD (Fin.last (scaleCap K))).val)

def countRootScan : Dialogue (counts (Fin 1) J n).menu (Fin 1 → Bool) :=
  (countReadAt J n (0 : Fin 1) Arbor.rootBitCounts).bind fun b => .stop (fun _ => b)

/-- Reserve the unused follow-up only after a failed final calibration. -/
def countSlack (I : Type) : ∀ z, (counts I J n).Code z → ℕ :=
  fun (z : I × Index J) (h : Fin (n+1)) =>
    if z.2.2 = false ∧ z.2.1 = Fin.last J ∧ Arbor.calBitCounts n h.val = false
    then n * steps (tick J) 10 else 0

theorem countSlack_eq (z : (menu I J n).Index) (h : (counts I J n).Code z) :
    countSlack J n I z h = probeSlack J n I z ((counts I J n).cast z h) := by
  simp only [countSlack, probeSlack, counts, Arbor.calBitCounts_eq, decide_eq_false_iff_not]
  split <;> simp_all

private theorem project_through {Ω X : Type} {q : Menu Ω} (d : Decoder q)
    (test : X → Dialogue q Bool) (test' : X → Dialogue d.menu Bool)
    (h : ∀ x, d.project (test x) = test' x) (xs : List X) :
    d.project (through test xs) = through test' xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [through, Decoder.project_bind, h]
    exact congrArg (Dialogue.bind (test' x)) (funext fun b => by
      cases b
      · exact ih
      · rfl)

private theorem project_countReadAt (i : I) (accept : ℝ → Bool) (test : ℕ → ℕ → Bool)
    (hzero : accept 0 = false) (ht : ∀ h : Fin (n+1), test n h.val = accept ((h.val:ℝ)/n)) :
    (counts I J n).project (readAt J n i accept) = countReadAt J n i test := by
  have hcal : (counts I J n).project (calibrateAt J n i) =
      through (countCalBit J n i) (List.finRange (J+1)) := by
    apply project_through
    intro j
    simp only [calBit, countCalBit, Dialogue.get, Decoder.project, counts, Arbor.calBitCounts_eq]
  rw [readAt, countReadAt, Decoder.project_bind, hcal]
  apply congrArg (Dialogue.bind (through (countCalBit J n i) (List.finRange (J+1))))
  funext o
  cases o <;> simp only [Dialogue.get, Decoder.project, counts, hzero, ht]

theorem project_scaleScan (K J n : ℕ) :
    (counts (Scales K) J n).project (scaleScan K J n) = countScaleScan K J n := by
  rw [scaleScan, countScaleScan, Decoder.project_bind]
  rw [project_through _ _ (fun i => countReadAt J n i Arbor.halfBitCounts)
    (fun i => project_countReadAt J n i halfBit Arbor.halfBitCounts
      (by norm_num [halfBit]) (fun h => Arbor.halfBitCounts_eq n h.val))]
  rfl

theorem project_rootScan :
    (counts (Fin 1) J n).project (rootScan J n) = countRootScan J n := by
  rw [rootScan, countRootScan, Decoder.project_bind]
  rw [project_countReadAt J n (0 : Fin 1) _ Arbor.rootBitCounts
    (by norm_num) (fun h => Arbor.rootBitCounts_eq n h.val)]
  rfl

end PathPrinting.Forest.Terminal

namespace PathPrinting.Forest.Arbor

open Dialogue Terminal

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ)

def countScaleWith (a n : ℕ) : Micro b c a ℕ :=
  let N := Fintype.card V
  let J := terminalIndex N
  (countScaleScan N J n).expand reserve
    (fun i : Scales N × Schedule.Index J => (issue (.scale i.1 i.2 : Op b c a)).votes n)
    (countSlack J n _)

def countRootWith {a : ℕ} (T : ℕ) (z : Symbol V a) (n : ℕ) : Micro b c a Bool :=
  let J := terminalIndex (Fintype.card V)
  ((countRootScan J n).expand reserve
    (fun i : Fin 1 × Schedule.Index J => (issue (.root T z i.2 : Op b c a)).votes n)
    (countSlack J n _)).post (fun v => v 0)

theorem countScaleWith_eq (a n : ℕ) : countScaleWith b c a n = scaleWith b c a n := by
  unfold countScaleWith scaleWith
  dsimp only
  rw [← project_scaleScan]
  apply (counts (Scales (Fintype.card V)) (terminalIndex (Fintype.card V)) n).project_expand
  · intro i
    exact votes_eq _ n
  · exact countSlack_eq _ _

theorem countRootWith_eq {a : ℕ} (T : ℕ) (z : Symbol V a) (n : ℕ) :
    countRootWith b c T z n = rootWith b c T z n := by
  unfold countRootWith rootWith
  dsimp only
  rw [← project_rootScan]
  apply congrArg (fun t : Micro b c a (Fin 1 → Bool) => t.post (fun v => v 0))
  apply (counts (Fin 1) (terminalIndex (Fintype.card V)) n).project_expand
  · intro i
    exact votes_eq _ n
  · exact countSlack_eq _ _

end PathPrinting.Forest.Arbor
