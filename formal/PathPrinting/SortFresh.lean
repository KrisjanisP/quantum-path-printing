module

public import PathPrinting.SortLaw
public import PathPrinting.ContestChoose

@[expose] public section
namespace PathPrinting.Electrical

/-- Common shot denominator m and tolerance 1/L. The fresh sample
passes at equality, unlike the strict initial ladder comparison. -/
def Board.atMost (m L w a : ℕ) : Bool := decide (a*L ≤ w*L+10*m)

theorem Board.atMost_iff {m L : ℕ} (hm : 0 < m) (hl : 0 < L) (w a : ℕ) :
    atMost m L w a = true ↔ (a:ℝ)/m ≤ (w:ℝ)/m + 2*(5*(1/(L:ℝ))) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  simp only [atMost,decide_eq_true_eq]
  rw [show (w:ℝ)/m + 2*(5*(1/(L:ℝ))) = (w*L+10*m:ℝ)/(m*L) by field_simp; ring,
      show (a:ℝ)/m = (a*L:ℝ)/(m*L) by field_simp,div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

noncomputable section
namespace Dial
open Paid SimpleGraph

variable {V : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V) (x y : V)
  (R : Rules) (b : Batch) (L : ℕ)

def countedEntry (w : ℕ) :=
  let probe := Paid.seq ((bandEdges C.P C.c (2^b.K) C.i D x y).map
    (fun z => (z,b.drawPrice))) fun
    | none => ret none
    | some e => (C.countProbe (D.deleteEdges {e.val}) x y (2^b.K)).send fun a =>
      if Board.atMost C.P.shots L w a.val then some e else none
  (probe.seq (C.qualify D x y (2^b.K) R)).send survives

/-- Pass only a count between the two fresh rows. Nulls, failed
ranks, and any duel outcome are included in the projection. -/
def countedChoice (call : Backup D) : Paid (Option (V × V)) :=
  (C.orderedCut D x y R b).seq fun z =>
    match z.1 with
    | none => ret none
    | some w =>
      (playFresh (duel call) (C.countedEntry D x y R b L w) b.count none).send
        (Option.map (direction D))

variable {L} (hp : 0 < C.P.shots) (hl : 0 < L) (he : C.P.θ = 1/(L:ℝ))
include hp hl he

theorem countedEntry_eq (w : ℕ) :
    C.countedEntry D x y R b L w = C.newEntry D x y R b ((w:ℝ)/C.P.shots) := by
  dsimp only [countedEntry,newEntry,atCut]
  congr 3
  funext e
  cases e with
  | none => simp [examineScore,send_ret]
  | some e =>
    rw [examineScore,← C.countProbe_eq,send_send]
    simp only [Board.atMost_iff hp hl,he]

theorem countedChoice_eq (call : Backup D) :
    C.countedChoice D x y R b L call = C.chooseFresh D x y R b call := by
  rw [countedChoice,chooseFresh,← C.orderedCut_eq hp,seq_send]
  congr 1
  apply funext
  rintro ⟨_|w,t⟩
  · rfl
  · simp only [C.countedEntry_eq D x y R b hp hl he]
    rfl

end Dial
end
end PathPrinting.Electrical
