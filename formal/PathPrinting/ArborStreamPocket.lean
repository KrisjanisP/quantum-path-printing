module

public import PathPrinting.ArborDeskPocket
public import PathPrinting.ArborStepSite

@[expose] public section
namespace PathPrinting.Forest

/-- Decode the index before interpreting the tail. No family of all
possible payloads is constructed. -/
def Pocket.sigma {I : Type} {S : I → Type} {m w : ℕ} (c : Pocket I m)
    (d : ∀ i, Pocket (S i) w) : Pocket (Sigma S) (m+w) where
  put z := SeedWalk.joinDigits m w (c.put z.1,(d z.1).put z.2)
  get x := do
    let p := (SeedWalk.joinDigits m w).symm x
    let i ← c.get p.1
    let s ← (d i).get p.2
    return ⟨i,s⟩
  get_put := by
    rintro ⟨i,s⟩
    simp only [Equiv.symm_apply_apply,c.get_put,Option.bind_eq_bind,Option.bind_some,(d i).get_put]
    rfl

namespace Arbor

def scaleSlotPocket (N : ℕ) (hN : 0 < N) (hu : 20 ≤ Nat.clog 2 N) :
    Pocket (ScaleSlot N) (2*Nat.clog 2 N) :=
  let c := Pocket.fin (8*N+1) (2*Nat.clog 2 N) (Nat.succ_le_of_lt (scale_bits hu))
  { put i := c.put ⟨i.val,i.isLt⟩
    get x := (c.get x).map fun v => clamp N hN v.val
    get_put := by
      intro i
      rw [c.get_put,Option.map_some,clamp_eq]
      apply congrArg some
      apply ScaleSlot.toFin_injective
      exact Fin.ext (scaleSlot_val N hN i.val (Nat.le_of_lt_succ i.isLt) i.dyadic) }

abbrev streamSpan (n a : ℕ) := 1+(2*digits n+deskSpan n a)

variable {n a : ℕ} (v : Fin n) (ha : a+22 ≤ digits n)

def streamPocket : Pocket (StreamState (Fin n) a) (streamSpan n a) :=
  let head := scaleSlotPocket (population n) (Fintype.card_pos_iff.mpr ⟨v⟩)
    (le_trans (by omega : 20 ≤ a+22) ha)
  (head.sigma (S := fun i => Desk (Fin n) i.val (a+2)) fun i =>
    deskPocket n a v ha i.val ⟨Nat.le_of_lt_succ i.isLt,i.dyadic⟩).opt

include v ha in
theorem streamSpan_le : streamSpan n a ≤ (deskWidth (a+2)+3)*digits n := by
  have hd : deskSpan n a ≤ deskWidth (a+2)*digits n := deskSpan_le n a v ha
  rw [streamSpan,Nat.add_mul]
  omega

theorem streamPocket_roundtrip (x : StreamState (Fin n) a) :
    (streamPocket v ha).get ((streamPocket v ha).put x) = some x :=
  (streamPocket v ha).get_put x

end Arbor
end PathPrinting.Forest
