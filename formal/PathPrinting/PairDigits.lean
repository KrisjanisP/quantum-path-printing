module

public import PathPrinting.FairDraw
public import PathPrinting.TapeDigits
public import PathPrinting.TimedStream

@[expose] public section
namespace PathPrinting.Forest
open SeedWalk

/-- Widths at the exponent used by the actual stream command. The two
extra confidence levels and three hierarchy levels are both included. -/
def cutDigits (n a : ℕ) :=
  2*halfSeed n + 4*spacing (2^baseLog n)*listSize n (a+5)

def tagDigits (n a : ℕ) :=
  2*Direction.side n + 4*1*trials (Direction.confidence n (a+5))

def pairWidth (n a : ℕ) := cutDigits n a + tagDigits n a

def pairDigits (n a : ℕ) : CurrentPair n (a+2) ≃ (Fin (pairWidth n a) → Bool) :=
  ((tapeDigits _ _ _).prodCongr (tapeDigits _ _ _)).trans (joinDigits _ _)

theorem pairDigits_cut {n a : ℕ} (p : CurrentPair n (a+2)) (i : Fin (cutDigits n a)) :
    pairDigits n a p (Fin.castAdd (tagDigits n a) i) = tapeDigits _ _ _ p.1 i :=
  Fin.append_left _ _ _

theorem pairDigits_tag {n a : ℕ} (p : CurrentPair n (a+2)) (i : Fin (tagDigits n a)) :
    pairDigits n a p (Fin.natAdd (cutDigits n a) i) = tapeDigits _ _ _ p.2 i :=
  Fin.append_right _ _ _

theorem pairWidth_le {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) {a : ℕ} (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    pairWidth n a ≤ tapeWidth (a+5) * Nat.clog 2 n := by
  intro n
  have h : Fintype.card (CurrentPair n (a+2)) ≤ 2^(tapeWidth (a+5) * Nat.clog 2 n) :=
    tape_card p 0 (a+5) (by omega)
  rw [Fintype.card_congr (pairDigits n a), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

noncomputable section

/-- One fresh, unit-price Boolean response for each position. -/
def flipTape : (n : ℕ) → Paid (Fin n → Bool)
  | 0 => Paid.ret (fun i => Fin.elim0 i)
  | n+1 => (ticket (uniformSymbol Bool) 1).seq fun b =>
    (flipTape n).send (Fin.cons (α := fun _ : Fin (n+1) => Bool) b)

theorem flipTape_eq (n : ℕ) : flipTape n = ticket (fairWord n) n := by
  induction n with
  | zero => simp [flipTape,Paid.ret,ticket,fairWord,PMF.pure_map]
  | succ n ih =>
    simp only [flipTape,ih,ticket,fairWord,Paid.seq,Paid.send,PMF.bind_map,PMF.map_comp,
      PMF.map_bind]
    congr 1
    funext b
    simp [Function.comp_def,Nat.add_comm]

def pairTicket (n a : ℕ) : Paid (CurrentPair n (a+2)) :=
  (flipTape (pairWidth n a)).send (pairDigits n a).symm

theorem pairTicket_eq (n a : ℕ) :
    pairTicket n a = ticket (uniformSymbol (CurrentPair n (a+2))) (pairWidth n a) := by
  rw [pairTicket,flipTape_eq,← fairWord_decode (pairDigits n a)]
  simp only [ticket,Paid.send,PMF.map_comp]
  rfl

def fairPair (n a : ℕ) := (pairTicket n a).map Prod.fst

theorem fairPair_eq (n a : ℕ) :
    fairPair n a = uniformSymbol (CurrentPair n (a+2)) := by
  simp [fairPair,pairTicket_eq,ticket,PMF.map_comp,Function.comp_def]
  exact PMF.map_id _

theorem fairPair_seed (V : Type) [Fintype V] (a : ℕ) :
    Instruction V (PairSlot V a) (PairSlot V a) (fairPair (Fintype.card V) a) 0 := by
  rw [fairPair_eq]
  exact .seed

end
end PathPrinting.Forest
