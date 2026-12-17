module

public import PathPrinting.TableLists
public import PathPrinting.TableLive

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

abbrev Slots (X : Type) (n : ℕ) := Fin n → Option X
abbrev Entry (V : Type) (R m : ℕ) :=
  (V × V) × Fin (R*2^m+1) × (Slots V R ⊕ V)
abbrev Panel (V : Type) (A R m : ℕ) := Slots (Entry V R m) (A*A)
abbrev Saved (V : Type) (A R m : ℕ) :=
  (Slots V A × Slots V A × Slots V A) × (Fin (m+1) ⊕ Panel V A R m)
abbrev Register (V : Type) (A R m : ℕ) :=
  ((Fin (m+1) × Slots V A × Slots V A) ⊕ Panel V A R m) × Slots (Saved V A R m) m

variable {V : Type} {A R m n j : ℕ}

def packEntry (R m : ℕ) (e : (V × V) × Cell V) : Entry V R m :=
  (e.1,capNat (R*2^m) e.2.1, Sum.map (packList R id) id e.2.2)

def packGrid (A R m : ℕ) (g : Grid V) : Panel V A R m :=
  packList (A*A) (packEntry R m) g

theorem packGrid_inj {g f : Grid V} (hg : Small A R n g) (hf : Small A R j f)
    (hn : n ≤ m) (hj : j ≤ m) (h : packGrid A R m g = packGrid A R m f) : g = f := by
  apply packList_inj hg.1 hf.1 _ h
  rintro ⟨k,d,b⟩ he ⟨k',d',b'⟩ he' hw
  obtain ⟨hd,hb⟩ := hg.2 _ he
  obtain ⟨hd',hb'⟩ := hf.2 _ he'
  simp only [packEntry,Prod.mk.injEq] at hw
  obtain ⟨rfl,hw,hh⟩ := hw
  have hl : d ≤ R*2^m := hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn))
  have hr : d' ≤ R*2^m := hd'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj))
  obtain rfl := capNat_inj hl hr hw
  suffices b = b' by rw [this]
  cases b <;> cases b' <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,id_eq] at hh ⊢
  · exact packList_inj (hb _ rfl) (hb' _ rfl) (by intros; assumption) hh
  · exact hh

variable [LinearOrder V]

def packFrame (A R m : ℕ) : Frame V → Saved V A R m
  | .left n X Z Y => ((packSet A X,packSet A Z,packSet A Y),.inl (capNat m n))
  | .right X Z Y l => ((packSet A X,packSet A Z,packSet A Y),.inr (packGrid A R m l))

def pack (A R m : ℕ) : State V → Register V A R m
  | .enter n X Y fs =>
      (.inl (capNat m n,packSet A X,packSet A Y),packList m (packFrame A R m) fs)
  | .leave g fs => (.inr (packGrid A R m g),packList m (packFrame A R m) fs)

end PathPrinting.Balls.Table
