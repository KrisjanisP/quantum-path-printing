module

public import PathPrinting.ArborBranchStep
public import PathPrinting.ArborPocket
public import PathPrinting.ArborStock

@[expose] public section
namespace PathPrinting.Forest

def Pocket.word (w : ℕ) : Pocket (Fin w → Bool) w :=
  Pocket.ofCodec (FieldCodec.ofEquiv (Equiv.refl _))

namespace Arbor

/-- Widths follow the products and option tags of `TallyState`. Both
walk counters use `40*u` bits and the current row uses `2*u` bits. -/
abbrev tallySpan (N a : ℕ) : ℕ :=
  let u := Nat.clog 2 (Fintype.card (Fin N))
  let walk := 40*u + (1+u)
  let tests := (1+(2*u+walk)) + rows (Fin N) a
  tests+(1+walk)

abbrev downSpan (N a w : ℕ) : ℕ :=
  let token := 1+w
  let exit := token+(1+token)
  let save := token+(1+exit)
  exit+(1+(tallySpan N a+(1+save)))

abbrev acrossSpan (w : ℕ) : ℕ :=
  let token := 1+w
  (token+(1+token))+(1+token)

private theorem tally_fields (N a : ℕ) (v : Fin N)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card (Fin N))) :
    let u := Nat.clog 2 (Fintype.card (Fin N))
    let B : ℕ := (2^baseLog (Fintype.card (Fin N)))^16
    let L := rows (Fin N) a
    N ≤ 2^u ∧ L ≤ 2^(2*u) ∧ B+1+1 ≤ 2^(40*u) ∧ L*B+1 ≤ 2^(40*u) := by
  let u := Nat.clog 2 (Fintype.card (Fin N))
  let B : ℕ := (2^baseLog (Fintype.card (Fin N)))^16
  let L := rows (Fin N) a
  let Q := scheme (.nil : (⊥ : SimpleGraph (Fin N)).Walk v v) 0 (a+3)
  have room : Q.ScanRoom u a := scheme_room _ 0 a (Nat.zero_le _) ha
  have hu : 20 ≤ u := room.large
  have huz : u ≤ 2^u := (Nat.lt_two_pow_self (n := u)).le
  have hz : 2 ≤ 2^u := ((by decide : 2 ≤ 20).trans hu).trans huz
  have one : Room (2^u) 1 0 := ⟨hz,by simp⟩
  have hn : Room (2^u) Q.N 2 := ⟨hz,room.scale.trans (by
    calc
      4*u ≤ u^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2^u)^2 := Nat.pow_le_pow_left huz _)⟩
  have hl : Room (2^u) Q.L 2 :=
    ⟨hz,room.positions.trans (Nat.pow_le_pow_left huz _)⟩
  have hs : B+1+1 ≤ 2^(40*u) :=
    ((((hn.pow 16).add one).add one).relax (by decide)).bits
  have hj : L*B+1 ≤ 2^(40*u) :=
    (((hl.mul (hn.pow 16)).add one).relax (by decide)).bits
  have hv : N ≤ 2^u := by simpa only [Fintype.card_fin] using room.vertices
  exact ⟨hv,hl.bits,hs,hj⟩

def tallyPocket (N a : ℕ) (v : Fin N)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card (Fin N))) :
    Pocket (TallyState (Fin N) a) (tallySpan N a) :=
  let u := Nat.clog 2 (Fintype.card (Fin N))
  let B : ℕ := (2^baseLog (Fintype.card (Fin N)))^16
  let L := rows (Fin N) a
  let vertex := Pocket.fin N u (by exact (tally_fields N a v ha).1)
  let row := Pocket.fin L (2*u) (by exact (tally_fields N a v ha).2.1)
  let single := (Pocket.fin (B+1+1) (40*u) (by exact (tally_fields N a v ha).2.2.1)).pair vertex.opt
  let joint := (Pocket.fin (L*B+1) (40*u) (by exact (tally_fields N a v ha).2.2.2)).pair vertex.opt
  ((row.pair single).opt.pair (Pocket.flags L)).pair joint.opt

def downPocket (N a : ℕ) (v : Fin N) (ha : a+20 ≤ Nat.clog 2 (Fintype.card (Fin N)))
    {H : Type} {w : ℕ} (c : Pocket H w) :
    Pocket (DownToken (Fin N) a H) (downSpan N a w) :=
  let exit := c.opt.pair c.opt.opt
  let save := c.opt.pair exit.opt
  exit.pair ((tallyPocket N a v ha).pair save.opt).opt

def acrossPocket {H : Type} {w : ℕ} (c : Pocket H w) :
    Pocket (AcrossToken H) (acrossSpan w) :=
  (c.opt.pair c.opt.opt).pair c.opt.opt

theorem tallySpan_le (N a : ℕ) (v : Fin N) (ha : a+20 ≤ Nat.clog 2 (Fintype.card (Fin N))) :
    tallySpan N a ≤ (a+140)*Nat.clog 2 (Fintype.card (Fin N)) := by
  have room := scheme_room (.nil : (⊥ : SimpleGraph (Fin N)).Walk v v) 0 a (Nat.zero_le _) ha
  have hu := room.large
  have hl : rows (Fin N) a ≤ (a+20)*Nat.clog 2 (Fintype.card (Fin N)) := room.linear
  simp only [tallySpan,Nat.add_mul] at hl ⊢
  omega

theorem downSpan_le (N a w : ℕ) (v : Fin N)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card (Fin N))) :
    downSpan N a w ≤ (a+150)*Nat.clog 2 (Fintype.card (Fin N)) + 5*w := by
  have ht := tallySpan_le N a v ha
  simp only [downSpan,Nat.add_mul] at ht ⊢
  omega

theorem acrossSpan_le (w : ℕ) : acrossSpan w ≤ 3*w+8 := by
  dsimp only [acrossSpan]
  omega

end Arbor
end PathPrinting.Forest
