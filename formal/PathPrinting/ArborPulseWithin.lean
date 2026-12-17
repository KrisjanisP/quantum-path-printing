module

public import PathPrinting.ArborAlternate

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader
open Ripple Bits

variable {d r l b k W m : ℕ} {u t : Pulse d r l}

private theorem Pulse.series_within (hc : Within m u.1 t.1) (he : t.2 = u.2)
    (b i : ℕ) :
    Within m (u.series b i).1 (t.series b i).1 ∧
      (t.series b i).2 = (u.series b i).2 := by
  induction i with
  | zero => exact ⟨Within.zero,rfl⟩
  | succ i ih =>
    exact ⟨ih.1.add hc,by simp only [Pulse.series,ih.2,he]⟩

private theorem Pulse.enter_within (hc : Within m u.1 t.1) (he : t.2 = u.2)
    (k : ℕ) (g : Stage b) :
    Within m (u.enter k g).1 (t.enter k g).1 ∧
      (t.enter k g).2 = (u.enter k g).2 := by
  obtain ⟨hs,hg⟩ := Pulse.series_within hc he b g.turns
  exact ⟨hs,by simp only [Pulse.enter,hg]⟩

private theorem Pulse.chain_within (hc : Within m u.1 t.1) (he : t.2 = u.2)
    (h : width b ≤ W) (phases : Chain b k) (z : Duo 7 W) :
    let x := u.chain h phases z
    let y := t.chain h phases z
    y.1 = x.1 ∧ Within m x.2.1 y.2.1 ∧ y.2.2 = x.2.2 := by
  induction phases generalizing z with
  | nil => exact ⟨rfl,Within.zero,rfl⟩
  | @next i q rest ih =>
    let z' := (q.code.wide h).run z
    let a := (wordAt (view h z' q.out) 1).toNat
    obtain ⟨hs,hg⟩ := Pulse.enter_within hc he i (stage b a i)
    obtain ⟨hz,hr,hf⟩ := ih z'
    dsimp only [a,z'] at hg hf
    exact ⟨hz,hs.add hr,by simp only [Pulse.chain,hg,hf]⟩

theorem Pulse.within (hc : Within m u.1 t.1) (he : t.2 = u.2)
    (D : Bits.Driver b k) (h : Bits.width b ≤ W) (z : Bits.Duo 7 W) :
    let x := Pulse.drive u D h z
    let y := Pulse.drive t D h z
    y.1 = x.1 ∧ Within m x.2.1 y.2.1 ∧ y.2.2 = x.2.2 :=
  Pulse.chain_within hc he h D.phases ((D.load.wide h).run z)

theorem Within.more {x y : Counts} (h : Within m x y) (k : ℕ) : Within (m+k) x y := by
  refine ⟨h.1,?_⟩
  rw [Nat.add_mul]
  exact h.2.trans (Nat.le_add_right _ _)

theorem Within.pay {x y : Counts} (h : Within m x y) {c k : ℕ}
    (hc : c ≤ k*x.2) : Within (m+k) x (y + (0,c)) := by
  change y.1 + 0 = x.1 ∧ y.2 + c ≤ (m+k)*x.2
  rw [Nat.add_zero,Nat.add_mul]
  exact ⟨h.1,Nat.add_le_add h.2 hc⟩

end PathPrinting.Physical.Reader
