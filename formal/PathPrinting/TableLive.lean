module

public import PathPrinting.TableShape

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid

variable {V : Type} {A R m n : ℕ} {ask : Node V}

def Fits (A : ℕ) (X Z Y : Finset V) := X.card ≤ A ∧ Z.card ≤ A ∧ Y.card ≤ A

/-- The stack index is the remaining depth at the active child. -/
inductive Stored (A R m : ℕ) : ℕ → List (Frame V) → Prop
  | nil : Stored A R m m []
  | left {n X Z Y fs} : Fits A X Z Y → Stored A R m (n+1) fs →
      Stored A R m n (.left n X Z Y :: fs)
  | right {n X Z Y l fs} : Fits A X Z Y → Small A R n l → Stored A R m (n+1) fs →
      Stored A R m n (.right X Z Y l :: fs)

theorem Stored.depth {fs : List (Frame V)} (h : Stored A R m n fs) :
    n + fs.length = m := by
  induction h with
  | nil => simp
  | left _ _ ih | right _ _ _ ih => simp only [List.length_cons]; omega

def Live (A R m : ℕ) : State V → Prop
  | .enter n X Y fs => X.card ≤ A ∧ Y.card ≤ A ∧ Stored A R m n fs
  | .leave g fs => ∃ n, Small A R n g ∧ Stored A R m n fs

theorem Live.start {X Y : Finset V} (hx : X.card ≤ A) (hy : Y.card ≤ A) :
    Live A R m (.enter m X Y []) := ⟨hx,hy,.nil⟩

variable [LinearOrder V]

theorem Live.advance (ha : Safe ask A R) {s u : State V} {i : ℕ}
    (hs : Live A R m s) (h : (u,i) ∈ (step ask s).support) : Live A R m u := by
  cases s with
  | enter n X Y fs =>
    obtain ⟨hx,hy,hfs⟩ := hs
    cases n with
    | zero =>
      obtain ⟨rfl,_⟩ : u = .leave [] fs ∧ i = 0 := by simpa [step,ret] using h
      exact ⟨_,Small.empty,hfs⟩
    | succ n =>
      obtain ⟨⟨q,j⟩,hq,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      have hu : descend n X Y fs q = u := congrArg Prod.fst he
      subst u
      have hh := ha X Y hx hy q j hq
      cases q with
      | inl g => exact ⟨_,Small.raise hh _,hfs⟩
      | inr Z =>
        rw [descend]
        split
        · exact ⟨hx,hh,.left ⟨hx,hh,hy⟩ hfs⟩
        · exact ⟨_,Small.empty,hfs⟩
  | leave g fs =>
    obtain ⟨n,hg,hfs⟩ := hs
    cases hfs with
    | nil =>
      obtain ⟨rfl,_⟩ : u = .leave g [] ∧ i = 0 := by simpa [step,ret] using h
      exact ⟨_,hg,.nil⟩
    | left hfit htail =>
      rw [step,ret] at h
      cases (PMF.mem_support_pure_iff _ _).mp h
      exact ⟨hfit.2.1,hfit.2.2,.right hfit hg htail⟩
    | right hfit hl htail =>
      rw [step,ret] at h
      cases (PMF.mem_support_pure_iff _ _).mp h
      exact ⟨_,hl.merge hg hfit.1 hfit.2.2,htail⟩

end PathPrinting.Balls.Table
