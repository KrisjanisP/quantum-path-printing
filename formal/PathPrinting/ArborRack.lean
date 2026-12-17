module

public import PathPrinting.ArborBins
public import PathPrinting.ArborNested
public import PathPrinting.ArborSplice
public import PathPrinting.PrepareWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Dialogue CutPlan

variable {Ω A B V : Type} {q : Menu Ω} {F : ∀ i, Finset (q.Answer i)} {l d e : ℕ}

/-- Between replies, count units of `l` bits for the current residual.
There is no bound here on evaluating the transition function. -/
def Packed (F : ∀ i, Finset (q.Answer i)) (t : Dialogue q A) (l d : ℕ) :=
  FitsSize F t (2^(d*l))

namespace Packed

theorem mono {t : Dialogue q A} (h : Packed F t l d) (he : d ≤ e) : Packed F t l e :=
  FitsSize.mono h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ he))

theorem stop (x : A) : Packed F (.stop x) l d :=
  (FitsSize.stop F x).mono (Nat.one_le_pow _ _ (by decide))

theorem post {t : Dialogue q A} (h : Packed F t l d) (g : A → B) :
    Packed F (t.post g) l d := FitsSize.post h g

theorem bind {t : Dialogue q A} {k : A → Dialogue q B} (h : Packed F t l d)
    (hl : 1 ≤ l) (hk : ∀ x, Packed F (k x) l e) : Packed F (t.bind k) l (d+(e+1)) := by
  have one : Room (2^l) 1 0 := ⟨(Room.full hl 1).base,by simp⟩
  exact (FitsSize.splice h hk).mono
    (((Room.full hl d).mul ((Room.full hl e).add one)).relax (by omega)).bits

theorem depth {t : Dialogue q A} {k : ℕ} (ht : Depth t k)
    (hl : 1 ≤ l) (hf : ∀ i, (F i).card ≤ 2^(d*l)) : Packed F t l ((d+1)*k) := by
  have one : Room (2^l) 1 0 := ⟨(Room.full hl 1).base,by simp⟩
  exact (ht.size hf).mono ((((Room.full hl d).add one).relax
    (e := d+1) (by omega)).pow k).bits

end Packed

/-- All the overload tests share the same suffix pool. The fixed
confidence exponent gives a *linear* bit budget for the subset mask. -/
theorem prepare_packed [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)
    {a : ℕ} (hw : Q.ScanRoom l a) (x y : V) (i : ℕ) (A : Q.Stamps)
    (single : Fin Q.L → V → V → Dialogue q (Option (V × V)))
    (joint : Finset (Fin Q.L) → V → V → Dialogue q (Option (V × V)))
    (hs : ∀ j v w, Packed F (single j v w) l e)
    (hj : ∀ m v w, Packed F (joint m v w) l e) :
    Packed F (prepare Q x y i A single joint) l (a+200+2*e) := by
  let R := Q.N^16+1
  let B := 2^(e*l)
  let C := 1+R*(Fintype.card V*B+1)
  let J := 1+Q.L*Q.N^16*(Fintype.card V*B+1)
  let read := fun j => count (single j) y R x
  have hr (j) : FitsSize F (read j) C := count_size (hs j) y R x
  have ho := overloaded_size (M := R) hr (fun j => count_leaves (single j) y R x)
    (fun z hz => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2))
    (Q.N^16) (List.finRange Q.L)
  rw [List.length_finRange,Fintype.card_finset,Fintype.card_fin] at ho
  have hl : 1 ≤ l := by have := hw.large; omega
  let z := 2^l
  have hz : 2 ≤ z := (Room.full hl 1).base
  have hu : l ≤ z := Nat.lt_two_pow_self.le
  have one : Room z 1 0 := ⟨hz,by simp⟩
  have vertices : Room z (Fintype.card V) 1 := ⟨hz,by rw [pow_one]; exact hw.vertices⟩
  have scale : Room z Q.N 2 := ⟨hz,by have := hw.scale; have := hw.large; nlinarith⟩
  have rows : Room z Q.L 2 := ⟨hz,hw.positions.trans (Nat.pow_le_pow_left hu _)⟩
  have masks : Room z (2^Q.L) (a+20) :=
    Room.of_bits hl (Nat.pow_le_pow_right (by decide) hw.linear)
  have step := (vertices.mul (Room.full hl e)).add one
  have limit := (scale.pow 16).add one
  have singleRoom := one.add (limit.mul step)
  have jointRoom := one.add ((rows.mul (scale.pow 16)).mul step)
  have overhead := (masks.mul ((rows.mul limit).add one)).mul (one.add (rows.mul singleRoom))
  have total := overhead.mul (jointRoom.add one)
  unfold prepare Packed
  refine (FitsSize.splice (M := J) ho ?_).mono (total.relax (by omega)).bits
  exact fun r => (count_size (hj (Q.marked A i ∪ r.1)) y (Q.L*Q.N^16) x).post _

end PathPrinting.Forest.Arbor
