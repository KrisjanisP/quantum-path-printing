module

public import PathPrinting.LightTest
public import PathPrinting.LightRow

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Forest Paid

theorem Answered.weaken {A : Type} {ok : A → Prop} {P Q : Prop} {z : Option A}
    (h : Answered ok P z) (hp : Q → P) : Answered ok Q z := by
  cases z with
  | none => exact fun hq => h (hp hq)
  | some _ => exact h

theorem Answered.pair {A : Type} {ok : A → Prop} {P Q W : Prop}
    {a b : Paid (Option A)} {t δ : ℝ} (hd : 0 ≤ δ)
    (ha : Meets a (Answered ok P) t δ) (hb : Meets b (Answered ok Q) t δ)
    (hw : W → P ∨ Q) :
    Meets (a.seq fun z => b.send (Electrical.prefer z)) (Answered ok W) (2*t) (2*δ) := by
  rw [two_mul,two_mul]
  apply ha.seq hd
  intro z hz
  exact hb.send fun _ hy => (hz.prefer hy).weaken hw

namespace Dial
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {b : Batch} {L : ℕ}
  {T B Z δ : ℝ} {e : D.edgeSet}

def both (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (B : ℝ)
    (b : Batch) (e : D.edgeSet) : Paid (Option (V × V)) :=
  let u := (Search.net D).tail e
  let v := (Search.net D).head e
  (C.exam D x y R B b e u v).seq fun a =>
    (C.exam D x y R B b e v u).send (prefer a)

def required (p : D.Walk x y) (R : Rules) (B : ℝ) (b : Batch) (e : D.edgeSet) :=
  ∃ i, Protected p (Search.net D) e R.D B R.ξ R.q ((2:ℝ)^b.K) i

def trial (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (B : ℝ)
    (b : Batch) (t : Finset ℕ) (d : Fin b.count → Option D.edgeSet) (j : Fin b.count) :=
  if j.val ∈ t then
    match d j with
    | none => ret none
    | some e => C.both D x y R B b e
  else ret none

def requiredAt (p : D.Walk x y) (R : Rules) (B : ℝ)
    (b : Batch) (t : Finset ℕ) (d : Fin b.count → Option D.edgeSet) (j : Fin b.count) :=
  j.val ∈ t ∧ ∃ e, d j = some e ∧ required p R B b e

namespace Installed
variable (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
include h hc

theorem allowance_nonneg : 0 ≤ C.allowance δ := by
  exact add_nonneg hc.risk.le (mul_nonneg (by norm_num) h.clock.precision.risk.le)

theorem both_meets (hr : IsResistance D x y Z) (hB : max 1 ((p.length:ℝ)-Z) ≤ B)
    (e : D.edgeSet) :
    Meets (C.both D x y R B b e) (Answered (Forward p R) (required p R B b e))
      (2*b.time T) (2*C.allowance δ) := by
  let u := (Search.net D).tail e
  let v := (Search.net D).head e
  have he : e.val = s(u,v) := (Search.net_ok D e).symm
  have ha : D.Adj u v := by rw [← SimpleGraph.mem_edgeSet,← he]; exact e.property
  unfold both
  refine Answered.pair (h.allowance_nonneg hc) (h.exam_meets hc hr hB he ha)
    (h.exam_meets hc hr hB (he.trans (Sym2.eq_swap ..)) ha.symm) ?_
  rintro ⟨i,hi⟩
  have hh := (Sym2.mk_eq_mk_iff (p := (u,v))
    (q := (p.getVert i,p.getVert (i+1)))).mp (he.symm.trans hi.2.2.1)
  simp only [Prod.mk.injEq,Prod.swap_prod_mk] at hh
  rcases hh with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
  · exact Or.inl ⟨i,hi,hi.1.1,hu'.symm,hv'.symm⟩
  · exact Or.inr ⟨i,hi,hi.1.1,hv'.symm,hu'.symm⟩

theorem trial_meets (hr : IsResistance D x y Z) (hB : max 1 ((p.length:ℝ)-Z) ≤ B)
    (t : Finset ℕ) (d : Fin b.count → Option D.edgeSet) (j : Fin b.count) :
    Meets (C.trial D x y R B b t d j)
      (Answered (Forward p R) (requiredAt p R B b t d j)) (2*b.time T) (2*C.allowance δ) := by
  have ht := h.clock.nonneg
  have htime : 0 ≤ 2*b.time T := by unfold Batch.time; positivity
  have hδ := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.allowance_nonneg hc)
  rw [trial]
  split
  · cases hE : d j with
    | none =>
      apply ret_meets _ htime hδ
      rintro ⟨_,e,he,_⟩
      simp [hE] at he
    | some e =>
      apply (h.both_meets hc hr hB e).weaken _ le_rfl le_rfl
      intro z hz
      apply hz.weaken
      rintro ⟨_,e',he',hh⟩
      rwa [show e = e' from Option.some.inj (hE.symm.trans he')]
  · rename_i hn
    exact ret_meets (fun hs => hn hs.1) htime hδ

end Installed
end Dial
end PathPrinting.Electrical
