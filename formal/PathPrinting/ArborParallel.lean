module

public import PathPrinting.QueryChain

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader
open Ripple Bits

variable {V A C : Type} {d r l p b k w : ℕ}

structure Simulates (R : Reader A d r l) (S : Reader C d r l) (H : Head V p d)
    (O : A → Word r) (W : C → Word r) (f : Counts →+ Counts) : Prop where
  turn_count : (S.turn H W).1 = f (R.turn H O).1
  turn_eq : (S.turn H W).2 = (R.turn H O).2
  decode_count : (S.decode H W).1 = f (R.decode H O).1
  decode_eq : (S.decode H W).2 = (R.decode H O).2

variable {R : Reader A d r l} {S : Reader C d r l} {H : Head V p d}
  {O : A → Word r} {W : C → Word r} {f : Counts →+ Counts}

theorem Simulates.series (h : R.Simulates S H O W f) (b i : ℕ) :
    (S.series H W b i).1 = f (R.series H O b i).1 ∧
      (S.series H W b i).2 = (R.series H O b i).2 := by
  induction i with
  | zero => simp [Reader.series]
  | succ i ih =>
    exact ⟨by simp only [Reader.series,ih.1,h.turn_count,map_add],
      by simp only [Reader.series,ih.2,h.turn_eq]⟩

theorem Simulates.enter (h : R.Simulates S H O W f) (k : ℕ) (g : Stage b) :
    (S.enter H W k g).1 = f (R.enter H O k g).1 ∧
      (S.enter H W k g).2 = (R.enter H O k g).2 := by
  obtain ⟨hc,he⟩ := h.series b g.turns
  exact ⟨hc,by simp only [Reader.enter,he]⟩

theorem Simulates.chain (h : R.Simulates S H O W f) (hw : width b ≤ w)
    (mchain : Chain b k) (m : Duo 7 w) :
    let t := S.chain H W hw mchain m
    let y := R.chain H O hw mchain m
    t.1 = y.1 ∧ t.2.1 = f y.2.1 ∧ t.2.2 = y.2.2 := by
  induction mchain generalizing m with
  | nil => simp [Reader.chain]
  | @next i q rest ih =>
    let m' := (q.code.wide hw).run m
    let a := (wordAt (view hw m' q.out) 1).toNat
    obtain ⟨hc,he⟩ := h.enter i (stage b a i)
    obtain ⟨hm,ht,hg⟩ := ih m'
    dsimp only [a,m'] at hc he hm ht hg
    simp only [Reader.chain,hm,hc,ht,hg,he,map_add,and_self]

theorem Simulates.drive (h : R.Simulates S H O W f) (D : Driver b k)
    (hw : width b ≤ w) (m : Duo 7 w) :
    let t := S.drive H W D hw m
    let y := R.drive H O D hw m
    t.1 = y.1 ∧ t.2.1 = f y.2.1 ∧ t.2.2 = y.2.2 :=
  h.chain hw D.phases ((D.load.wide hw).run m)

end PathPrinting.Physical.Reader
