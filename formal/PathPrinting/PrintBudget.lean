module

public import PathPrinting.BudgetGlobal
public import PathPrinting.PrintProof

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Paid Locality

variable {V I : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ T : ℝ} {C : Scheme}
  {read : Fetch V I} {slots : List I}

def coefficient (C : Scheme) (a : ℝ) (n : ℕ) :=
  (C.depth:ℝ)*(C.light*Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ)
    + C.heavy*C.multiplier a)

def price (C : Scheme) (a : ℝ) (n d : ℕ) (W : ℝ) :=
  C.coefficient a n * Real.sqrt (d*W)

namespace Sound
variable (h : C.Sound p c β μ a M δ)
include h

theorem global (hw : TrueCall G s t w μ) (ht : C.Invoice G c a D x y T) :
    T ≤ C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c))) := by
  obtain ⟨l,r,hl,hr,hb⟩ := ht
  have hl' := hl.bill_le hw.witness h.density h.unit h.balance.2 h.balance.1 (h.length hw.witness)
    (C.ordinaryAt G c) (fun k => h.front_ordinary hw (hl.front hw.witness h.density h.unit k).1)
  have hr' := hr.bill_le hw.witness h.density h.unit h.balance.2 h.balance.1 (h.length hw.witness)
    (C.reserveAt G c a) (fun k => h.front_total hw (hr.front hw.witness h.density h.unit k).1)
  apply hb.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hl' C.light_nonneg)
    (mul_le_mul_of_nonneg_left hr' h.heavy_nonneg)).trans
  exact le_of_eq (by unfold price coefficient depth; ring)

theorem price_mono {d K : ℕ} {W : ℝ} (hd : d ≤ K) (hw : 0 ≤ W) (hm : W ≤ M) :
    C.price a (Fintype.card V) d W ≤ C.price a (Fintype.card V) K M := by
  have hn := h.room.size
  have hl := C.light_nonneg
  have hh := h.heavy_nonneg
  have hC : 0 ≤ C.coefficient a (Fintype.card V) := by
    unfold coefficient multiplier
    positivity
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr hd)
    hm hw (Nat.cast_nonneg _))) hC

theorem prints_of [DecidableEq V] {ε : ℝ} (hw : TrueCall G s t w μ)
    (ho : Ensures (C.build G c slots (2*C.depth) D read x y).eval
      (C.Output G c a D read x y w.length) ε) :
    let r := C.printer G c slots
    Meets ((r.writer D read).run r.fuel (r.start D x y)) (Delivered D read x y w.length)
      (C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c)))) ε := by
  let k := 2*C.depth
  let J := C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c)))
  have hu : Meets ((Script.load read).run (Script.fuel k)
      (fun r => C.build G c slots k D r x y)) (Delivered D read x y w.length)
      (J-w.length) ε := by
    rw [Script.load_run,(C.build_fits G c slots k D read x y).run]
    apply ho.meets
    rintro z t ⟨hd,hb⟩
    have ht : t+w.length*(1+(C.fee:ℝ)) ≤ J := h.global hw hb
    exact ⟨hd,by linarith [show (0:ℝ) ≤ w.length*C.fee by positivity]⟩
  have hs := Scribe.surcharge_meets (fee := 1) (d := w.length) hu (by
    rintro _ ⟨_,q,hq,hspell⟩
    exact hspell.length.le.trans hq.le)
  rw [Nat.cast_one,mul_one,sub_add_cancel] at hs
  exact hs

theorem prints [DecidableEq V] (hw : TrueCall G s t w μ) (hr : Represents D read)
    (hi : ∀ i, i ∈ slots) :
    let r := C.printer G c slots
    Meets ((r.writer D read).run r.fuel (r.start D x y)) (Delivered D read x y w.length)
      (C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c))))
      (C.A.treeRisk δ (2*C.depth)) :=
  h.prints_of hw (h.recursive hi _ hw hr
    (Enough.root h.balance.1 h.balance.2 (h.length hw.witness) _))

end Sound
end PathPrinting.Electrical.Scheme
