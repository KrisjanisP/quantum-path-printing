module

public import PathPrinting.MeterWriter
public import PathPrinting.ScribeBranch
public import PathPrinting.StreamBudget
public import PathPrinting.ScaleRange

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal

abbrev CurrentPair (n a : ℕ) :=
  Coins (halfSeed n) (spacing (2^baseLog n)) (listSize n (a+3)) × DirectionTape n (a+3)

def counterCap (n T : ℕ) := (2^baseLog n)^12*T

abbrev WorkCell (V : Type) [Fintype V] (T a : ℕ) :=
  Option (Cell V (memory (Fintype.card V) (a+3)) (counterCap (Fintype.card V) T))

abbrev Desk (V : Type) [Fintype V] (T a : ℕ) :=
  Scribe.Office (CurrentPair (Fintype.card V) a) (WorkCell V T a)
    (attempts (Fintype.card V) a) (2*counterCap (Fintype.card V) T+1)

structure ScaleSlot (n : ℕ) where
  val : ℕ
  isLt : val < 8*n+1
  dyadic : ∃ k : ℕ, val = 2^k

def ScaleSlot.toFin {n : ℕ} (s : ScaleSlot n) : Fin (8*n+1) :=
  ⟨s.val, s.isLt⟩

theorem ScaleSlot.toFin_injective {n : ℕ} : Function.Injective (ScaleSlot.toFin (n := n)) := by
  intro ⟨x, hx, dx⟩ ⟨y, hy, dy⟩ h
  have : x = y := congrArg Fin.val h
  cases this
  rfl

noncomputable instance (n : ℕ) : Fintype (ScaleSlot n) :=
  Fintype.ofInjective ScaleSlot.toFin ScaleSlot.toFin_injective

def scaleSlot (n : ℕ) (hn : 0 < n) (x : ℕ) : ScaleSlot n := by
  classical
  exact if h : x ≤ 8*n ∧ ∃ k : ℕ, x = 2^k then
    ⟨x, by omega, h.2⟩
  else
    ⟨1, by omega, ⟨0, by simp⟩⟩

theorem scaleSlot_val (n : ℕ) (hn : 0 < n) (x : ℕ)
    (h : x ≤ 8*n) (hd : ∃ k : ℕ, x = 2^k) :
    (scaleSlot n hn x).val = x := by
  simp [scaleSlot, h, hd]

/-- No graph or witness walk occurs in the type of the live state. -/
abbrev StreamState (V : Type) [Fintype V] (a : ℕ) :=
  Scribe.Phases (fun T : ScaleSlot (Fintype.card V) => Desk V T.val (a+2))

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} (p : G.Walk s t)
  (T a : ℕ) (c : V → ℕ) (f : V ↪ Bits (Direction.width (Fintype.card V)))
  (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V))

def atDesk : Scribe.Retry V (CurrentPair (Fintype.card V) a) (WorkCell V T a) :=
  let n := Fintype.card V
  (controller p T a c f).writer (fun z : CurrentPair n a => seeds e z.1)
    (fun z => seeds g z.2) (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^(a+2))

theorem desk_run (hT : T ≤ 8*Fintype.card V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    let P := atDesk p T a c f e g
    P.step.run (2^(60*Nat.clog 2 n)) (P.draw P.count) =
      (liveScale p T a c f e g).send Scribe.Retry.done := by
  intro n P
  obtain ⟨hN,_,_,hk,_⟩ := scheme_window p T a hT ha
  have hu : 20 ≤ Nat.clog 2 n := by unfold n; omega
  have hb := budget_bits hu (fuel_bits hu hN hT) hk
  exact (controller p T a c f).writer_run (fun z : CurrentPair n a => seeds e z.1)
    (fun z => seeds g z.2) (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^(a+2)) _ hb

def writerStep : Scribe V (StreamState V a) :=
  let n := Fintype.card V
  let first := (scaleCall G s t c n (2*n^2) (1/(n:ℝ)^(a+2))).send
    (scaleSlot n (Fintype.card_pos_iff.mpr ⟨s⟩))
  let P := fun i : ScaleSlot n => atDesk p i.val (a+2) c f e g
  Scribe.branch (S := fun i : ScaleSlot n => Desk V i.val (a+2)) first
    (fun i => (P i).step) (fun i => (P i).draw (P i).count)

/-- The scale clamp is inert on the whole support, including wrong
estimates. Each later tick draws and tests a pair or takes one cell step. -/
theorem writer_eq (hr : G.Reachable s t) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    (writerStep p a c f e g).run (streamFuel (Fintype.card V)) none =
      (onlineLaw hr a c f e g).send Scribe.Retry.done := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  erw [writerStep,streamFuel,Scribe.branch_run,Paid.seq_send,onlineLaw,Paid.send_seq]
  apply Paid.seq_congr
  intro x i hx
  have ht := (Terminal.scaleCall_range G s t c hn _ hx).2
  have he := scaleSlot_val n hn x ht (Terminal.scaleCall_dyadic G s t c _ hx)
  refine (desk_run p (scaleSlot n hn x).val (a+2) c f e g
    (he.le.trans ht) (by omega)).trans ?_
  rw [he,live_independent p (Classical.choice hr)]

end PathPrinting.Forest
