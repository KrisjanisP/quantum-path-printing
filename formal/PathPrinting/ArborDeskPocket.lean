module

public import PathPrinting.ArborPocket
public import PathPrinting.ArborCountPlug
public import PathPrinting.PairDigits
public import PathPrinting.StreamSpace

@[expose] public section
namespace PathPrinting.Forest.Arbor

open CutPlan

namespace DeskCodec

/-- Store the length followed by the payload, padding only beyond the
stored length. The decoder reads exactly that prefix. -/
def bufferPocket (b : ℕ) : Pocket (Buffer b) (b+b) :=
  let len := Pocket.fin (b+1) b (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  let join := SeedWalk.joinDigits b b
  { put a := join (len.put a.1,fun i =>
      if hi : i.val < a.1.val then a.2 ⟨i.val,hi⟩ else false)
    get x := do
      let p := join.symm x
      let l ← len.get p.1
      return ⟨l,fun i => p.2 ⟨i.val,i.isLt.trans_le (Nat.le_of_lt_succ l.isLt)⟩⟩
    get_put := by
      rintro ⟨l,bits⟩
      simp only [Equiv.symm_apply_apply,len.get_put,Option.bind_eq_bind,Option.bind_some]
      congr 1
      congr 1
      funext i
      simp [i.isLt] }

abbrev cellSpan (u b w : ℕ) := 1+(u+(b+((b+b)+w)))

def cellPocket (N : ℕ) (lim : Limits) (B u w : ℕ) (hN : N ≤ 2^u) (hB : B+1 ≤ 2^w) :
    Pocket (Cell (Fin N) lim B) (cellSpan u lim.size w) :=
  let pin := Pocket.fin N u hN
  let frames := Pocket.fin (lim.size+1) lim.size (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  let counter := Pocket.fin (B+1) w hB
  Pocket.boolean.pair (pin.pair (frames.pair ((bufferPocket lim.size).pair counter)))

end DeskCodec

/-- The tape uses its exact width. The other fields are the attempt
counter, office tag, write bit, fuel counter, and optional work cell. -/
abbrev deskSpan (N a : ℕ) : ℕ :=
  let u := Nat.clog 2 N
  let b := (memory N (a+5)).size
  2*u+(1+(pairWidth N a+(1+(50*u+(1+DeskCodec.cellSpan u b (50*u))))))

def deskPocket (N a : ℕ) (v : Fin N) (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin N)))
    (T : ℕ) (ht : SizeOK (Fin N) T) : Pocket (Desk (Fin N) T (a+2)) (deskSpan N a) :=
  let u := Nat.clog 2 N
  let B := counterCap N T
  let lim := memory N (a+5)
  have hu : 20 ≤ Nat.clog 2 N := by rw [Fintype.card_fin] at ha; omega
  have hw := scheme_window (.nil : (⊥ : SimpleGraph (Fin N)).Walk v v) T (a+2) ht.1
    (by omega)
  have hbase : 2^baseLog N ≤ 4*u := by
    simpa only [u,scheme,Fintype.card_fin] using hw.1
  have hatt : attempts N (a+2) ≤ u^2 := by
    simpa only [u,Fintype.card_fin] using hw.2.2.2.1
  have hT : T ≤ 8*N := by simpa only [Fintype.card_fin] using ht.1
  have hf : 2*B+1 < 2^(50*u) := fuel_bits hu hbase hT
  let tries := Pocket.fin (attempts N (a+2)+1) (2*u) (attempts_bits hatt)
  let tape := Pocket.ofCodec (FieldCodec.ofEquiv (pairDigits N a))
  let fuel := Pocket.fin (2*B+1+1) (50*u) (Nat.succ_le_of_lt hf)
  let work := (DeskCodec.cellPocket N lim B u (50*u) (Nat.le_pow_clog (by decide) N)
    (by omega)).opt
  let code := tries.pair (tape.pair (Pocket.boolean.pair (fuel.pair work))).opt
  by
    unfold Desk WorkCell
    rw [Fintype.card_fin]
    exact code

theorem deskSpan_le (N a : ℕ) (v : Fin N) (ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin N))) :
    deskSpan N a ≤ deskWidth (a+2)*Nat.clog 2 (Fintype.card (Fin N)) := by
  let u := Nat.clog 2 N
  let b := (memory N (a+5)).size
  have hu : 1 ≤ u := by dsimp [u]; rw [Fintype.card_fin] at ha; omega
  have hp : pairWidth N a ≤ tapeWidth (a+5)*u := by
    simpa only [u,Fintype.card_fin] using
      (pairWidth_le (.nil : (⊥ : SimpleGraph (Fin N)).Walk v v) ha)
  rw [Fintype.card_fin]
  change deskSpan N a ≤ deskWidth (a+2)*u
  have hd : deskWidth (a+2)*u = 107*u+tapeWidth (a+5)*u+3*b := by
    change (107+tapeWidth (a+5)+3*(612+3*(10+2*(a+5+7))))*u = _
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    rfl
  rw [hd]
  change 2*u+(1+(pairWidth N a+(1+(50*u+(1+DeskCodec.cellSpan u b (50*u)))))) ≤ _
  dsimp only [DeskCodec.cellSpan]
  omega

end PathPrinting.Forest.Arbor
