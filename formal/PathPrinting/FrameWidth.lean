module

public import PathPrinting.FrameData
public import PathPrinting.TableLists

@[expose] public section
namespace PathPrinting.Electrical.Spool

abbrev FrameCode (V I : Type) := V × I × V × V × Bool
/-- Outer option for startup, active pair or failure, then bounded
frame cells. The encoding need not use every bit pattern. -/
abbrev Store (V I : Type) (d : ℕ) :=
  Option (Option (V × V) × (Fin d → Option (FrameCode V I)))

def frameCode {V I : Type} (f : Frame V I) : FrameCode V I :=
  (f.edge.src, f.edge.slot, f.edge.dst, f.target, f.right)

theorem frameCode_injective {V I : Type} : Function.Injective (frameCode : Frame V I → _) := by
  intro ⟨⟨a,b,c⟩,t,r⟩ ⟨⟨a',b',c'⟩,t',r'⟩ h
  simp only [frameCode, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl

def pack {V I : Type} {d : ℕ} : Option (State V I d) → Store V I d :=
  Option.map fun s => (s.active, Balls.Table.packList d frameCode s.stack)

theorem pack_injective {V I : Type} {d : ℕ} :
    Function.Injective (pack : Option (State V I d) → Store V I d) := by
  intro a b h
  cases a with
  | none => cases b <;> simp [pack] at h ⊢
  | some a =>
    cases b with
    | none => simp [pack] at h
    | some b =>
      simp only [pack, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have hs : a.stack = b.stack :=
        Balls.Table.packList_inj a.fits b.fits (by intros; apply frameCode_injective; assumption) h.2
      cases a
      cases b
      simp_all

theorem card_prod {X Y : Type} [Fintype X] [Fintype Y] {a b : ℕ}
    (hx : Fintype.card X ≤ 2^a) (hy : Fintype.card Y ≤ 2^b) :
    Fintype.card (X × Y) ≤ 2^(a+b) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul hx hy

theorem card_option {X : Type} [Fintype X] {a : ℕ}
    (hx : Fintype.card X ≤ 2^a) :
    Fintype.card (Option X) ≤ 2^(a+1) := by
  rw [Fintype.card_option, pow_add]
  simp only [pow_one]
  have h : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
  omega

theorem store_card {V I : Type} [Fintype V] [Fintype I] {u d : ℕ}
    (hu : 0 < u) (hv : Fintype.card V ≤ 2^u) (hi : Fintype.card I ≤ 2^u) :
    Fintype.card (Store V I d) ≤ 2^(4*u + d*(6*u)) := by
  have hb : Fintype.card Bool ≤ 2^1 := by decide
  have hf : Fintype.card (FrameCode V I) ≤ 2^(4*u+1) := by
    have h := card_prod hv (card_prod hi (card_prod hv (card_prod hv hb)))
    have he : u + (u + (u + (u + 1))) = 4*u+1 := by omega
    simpa only [FrameCode, he] using h
  have hs : Fintype.card (Fin d → Option (FrameCode V I)) ≤ 2^(d*(6*u)) := by
    have hc : Fintype.card (Option (FrameCode V I)) ≤ 2^(6*u) := by
      apply (card_option hf).trans
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_comm d (6*u), pow_mul]
    simpa [Fintype.card_fun] using Nat.pow_le_pow_left hc d
  have ha : Fintype.card (Option (V × V)) ≤ 2^(3*u) := by
    apply (card_option (card_prod hv hv)).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (card_option (card_prod ha hs)).trans
  exact Nat.pow_le_pow_right (by decide) (by omega)

end PathPrinting.Electrical.Spool
