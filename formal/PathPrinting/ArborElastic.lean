module

public import PathPrinting.ArborParallel

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader
open Ripple Bits

def Within (m : ℕ) (u v : Counts) : Prop :=
  v.1 = u.1 ∧ v.2 ≤ m*u.2

theorem Within.zero {m : ℕ} : Within m 0 0 := by
  exact ⟨rfl,Nat.zero_le _⟩

theorem Within.add {m : ℕ} {u₁ v₁ u₂ v₂ : Counts}
    (h₁ : Within m u₁ v₁) (h₂ : Within m u₂ v₂) :
    Within m (u₁+u₂) (v₁+v₂) := by
  change v₁.1 + v₂.1 = u₁.1 + u₂.1 ∧ v₁.2 + v₂.2 ≤ m * (u₁.2 + u₂.2)
  rw [Nat.mul_add]
  exact ⟨congrArg₂ Nat.add h₁.1 h₂.1,Nat.add_le_add h₁.2 h₂.2⟩

variable {V A C : Type} {d r l p b k w m : ℕ}

structure Refines (R : Reader A d r l) (S : Reader C d r l) (H : Head V p d)
    (O : A → Word r) (W : C → Word r) (m : ℕ) : Prop where
  turn_count : Within m (R.turn H O).1 (S.turn H W).1
  turn_eq : (S.turn H W).2 = (R.turn H O).2
  decode_count : Within m (R.decode H O).1 (S.decode H W).1
  decode_eq : (S.decode H W).2 = (R.decode H O).2

variable {R : Reader A d r l} {S : Reader C d r l} {H : Head V p d}
  {O : A → Word r} {W : C → Word r}

private theorem Refines.series (h : R.Refines S H O W m) (b i : ℕ) :
    Within m (R.series H O b i).1 (S.series H W b i).1 ∧
      (S.series H W b i).2 = (R.series H O b i).2 := by
  induction i with
  | zero => exact ⟨Within.zero,rfl⟩
  | succ i ih =>
    exact ⟨ih.1.add h.turn_count,by simp only [Reader.series,ih.2,h.turn_eq]⟩

private theorem Refines.enter (h : R.Refines S H O W m) (k : ℕ) (g : Stage b) :
    Within m (R.enter H O k g).1 (S.enter H W k g).1 ∧
      (S.enter H W k g).2 = (R.enter H O k g).2 := by
  obtain ⟨hc,he⟩ := h.series b g.turns
  exact ⟨hc,by simp only [Reader.enter,he]⟩

private theorem Refines.chain (h : R.Refines S H O W m) (hw : width b ≤ w)
    (phases : Chain b k) (z : Duo 7 w) :
    let t := S.chain H W hw phases z
    let y := R.chain H O hw phases z
    t.1 = y.1 ∧ Within m y.2.1 t.2.1 ∧ t.2.2 = y.2.2 := by
  induction phases generalizing z with
  | nil => exact ⟨rfl,Within.zero,rfl⟩
  | @next i q rest ih =>
    let z' := (q.code.wide hw).run z
    let a := (wordAt (view hw z' q.out) 1).toNat
    obtain ⟨hc,he⟩ := h.enter i (stage b a i)
    obtain ⟨hm,ht,hg⟩ := ih z'
    dsimp only [a,z'] at he hg
    exact ⟨hm,hc.add ht,by simp only [Reader.chain,hg,he]⟩

theorem Refines.drive (h : R.Refines S H O W m) (D : Driver b k)
    (hw : width b ≤ w) (z : Duo 7 w) :
    let t := S.drive H W D hw z
    let y := R.drive H O D hw z
    t.1 = y.1 ∧ Within m y.2.1 t.2.1 ∧ t.2.2 = y.2.2 :=
  h.chain hw D.phases ((D.load.wide hw).run z)

end PathPrinting.Physical.Reader
