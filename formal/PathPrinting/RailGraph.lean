module

public import PathPrinting.ParityTable
public import PathPrinting.RailNames

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n K : ℕ}

/-- Heap indices 1 through 4r-1 on each side, both tracks at every
column boundary, and isolated padding (including the two heap zeros). -/
abbrev Point (r q n : ℕ) :=
  (Bool × Fin (4*r)) ⊕ (Row r × Fin (q+1) × ZMod 2) ⊕ Fin (n-4*r*(q+3))

def hub (s : Bool) (i : Fin (4*r)) : Point r q n := .inl (s,i)
def rail (w : Row r) (j : Fin (q+1)) (a : ZMod 2) : Point r q n := .inr (.inl (w,j,a))

def root (hr : 0 < r) (s : Bool) : Point r q n := hub s ⟨1,by omega⟩

def leaf (w : Row r) : Fin (4*r) :=
  ⟨2*r + (if w.1 then r else 0) + w.2.val,by split <;> omega⟩

theorem leaf_range (w : Row r) : 2*r ≤ (leaf w).val := by simp [leaf]; omega

theorem leaf_inj : Function.Injective (leaf (r := r)) := by
  rintro ⟨a,i⟩ ⟨c,j⟩ h
  have he := congrArg Fin.val h
  cases a <;> cases c <;> simp [leaf,Fin.ext_iff] at he ⊢ <;> omega

def endAt (q : ℕ) (s : Bool) : Fin (q+1) := if s then Fin.last q else 0

def digit (x : Board r q b) (w : Row r) (i : Fin q) : ZMod 2 :=
  if (x w i).1 then 1 else 0

/-- A fixed link joins each leaf to the zero track at its end. -/
inductive Link (x : Board r q b) : Point r q n → Point r q n → Prop where
  | fork (s : Bool) (u v : Fin (4*r)) (hv : 2 ≤ v.val) (he : v.val/2 = u.val) :
      Link x (hub s u) (hub s v)
  | dock (s : Bool) (w : Row r) : Link x (hub s (leaf w)) (rail w (endAt q s) 0)
  | step (w : Row r) (i : Fin q) (a : ZMod 2) :
      Link x (rail w i.castSucc a) (rail w i.succ (a + digit x w i))

theorem Link.ne {x : Board r q b} {u v : Point r q n} (h : Link x u v) : u ≠ v := by
  cases h with
  | fork s u v hv he =>
    intro h
    have := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj h)).2
    omega
  | dock => simp [hub,rail]
  | step => simp [rail,Fin.ext_iff]

def graph (x : Board r q b) : SimpleGraph (Point r q n) where
  Adj u v := Link x u v ∨ Link x v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).ne rfl⟩

theorem adj {x : Board r q b} {u v : Point r q n} :
    (graph x).Adj u v ↔ Link x u v ∨ Link x v u := Iff.rfl

theorem names (hr : 0 < r) (hk : K < n) (hp : 0 < K) (hn : 4*r*(q+3) ≤ n) :
    ∃ f : Point r q n ≃ Fin n, f (root hr false) = first hk ∧ f (root hr true) = last hk := by
  have hc : Fintype.card (Point r q n) = n := by
    simp only [Point,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,ZMod.card]
    rw [show 2*(4*r) + (2*r*((q+1)*2) + (n-4*r*(q+3))) =
      4*r*(q+3)+(n-4*r*(q+3)) by ring]
    omega
  obtain ⟨f,hs,ht⟩ := name_pins hk hp hc.le (root (q := q) (n := n) hr false)
    (root hr true) (by simp [root,hub])
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨f.injective,by simpa using hc⟩
  exact ⟨Equiv.ofBijective f hb,hs,ht⟩

end PathPrinting.Hidden.Rail
