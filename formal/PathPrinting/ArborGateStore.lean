module

public import PathPrinting.ArborRowObserve
public import PathPrinting.ArborGateMeter
public import PathPrinting.ArborGatePrint

@[expose] public section
namespace PathPrinting.Forest.Arbor.Order
open Physical.LocalBit

variable {n a : ℕ} {X : Type}

/-- Local arithmetic storage for a single request. Save and toss use none. -/
def Stock : {X : Type} → Order n a X → Type
  | _, .save _ | _, .flip => Unit
  | _, .walk L => Bits.Flat.Store (Bits.width L.width)

def clear : {X : Type} → (o : Order n a X) → o.Stock
  | _, .save _ | _, .flip => ()
  | _, .walk _ => (false,Vector.replicate _ false)

def toDirty : {X : Type} → (o : Order n a X) → o.Stock → o.Dirty
  | _, .save _, _ | _, .flip, _ => ()
  | _, .walk _, v => Bits.Flat.liveDeck v

theorem stock_card (ha : a+22 ≤ digits n) (o : Order n a X) (h : o.Ready) :
    Nat.card o.Stock ≤ 2^(880*digits n) := by
  cases o with
  | save | flip =>
    change Nat.card Unit ≤ _
    rw [Nat.card_eq_fintype_card,Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)
  | walk L =>
    rw [Stock,Bits.Flat.store_card]
    apply Nat.pow_le_pow_right (by decide)
    have hw := L.fits ha h
    omega

def blankOps : Order n a X → ℕ
  | .save _ | .flip => 0
  | .walk L => blankPrice L.width L.stages

theorem blankOps_eq (o : Order n a X) : o.blankOps = o.blankFee := by
  cases o with
  | save | flip => rfl
  | walk L => exact blankPrice_eq _ _

end PathPrinting.Forest.Arbor.Order
