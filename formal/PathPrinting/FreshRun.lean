module

public import PathPrinting.FreshLast
public import PathPrinting.RunAmplify

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Confidence Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {L i m n : ℕ}
  {T B M Z : ℝ} {e : D.edgeSet}

def totalRisk (C : Dial V) (R : Rules) (m n : ℕ) :=
  C.stepRisk R m n + R.finalLoss C.err (R.tail m) + C.endRisk

/-- Every allowance is independent of the chosen B. In particular
the number of trials can be set before sampling the batch. -/
structure Budget (C : Dial V) (R : Rules) (m n : ℕ) : Prop where
  precise : C.Precise R
  wrong : C.pathRisk R m n ≤ 1/4
  final : C.endRisk ≤ 1/3
  right : C.totalRisk R m n ≤ R.rate/4

namespace Installed
variable (h : C.Installed G p R L T) (hb : C.Budget R m n)
include h hb

theorem rejects (hp : 0 < p.length) (h1 : 1 ≤ B)
    (hr : IsResistance D x y Z) (hB : (p.length:ℝ)-Z ≤ B) (hn : p.length ≤ n)
    (he : e.val = s(u,v)) (adj : D.Adj u v) (hw : ¬ adj.toWalk.IsSubwalk p) :
    R.rate ≤ chance (C.test D R B m n x y e u) {false} := by
  have hl := (h.path_loop hb.precise hp h1 hr hB m n hn u).trans hb.wrong
  have ht := chance_bind_lower (C.loop D R B m n x y u) (C.conclude D R B m)
    {a | stopped (go R B) (C.OnPath p R L u) True a} (stillTrue p) (sq_nonneg _)
    (h.path_last hb.precise (u := u) m (B := B))
  have hmid : 3/4*(passageRate R.γ R.d)^2 ≤
      chance ((C.loop D R B m n x y u).bind (C.conclude D R B m)) (stillTrue p) := by
    apply le_trans _ ht
    exact mul_le_mul_of_nonneg_right (by linarith [chance_good hl]) (sq_nonneg _)
  have hread := (h.end_bound he).sound
  apply le_trans _ (chance_bind_lower _ (decidePair u (C.final D e u)) (stillTrue p) {false}
    (show 0 ≤ 1-C.endRisk by linarith [hb.final])
    (hread.reject (p.isPath_of_length_eq_dist h.shortest) he adj hw h.end_nonneg))
  unfold Rules.rate rejectRate
  apply le_trans _ (mul_le_mul hmid (show 2/3 ≤ 1-C.endRisk by linarith [hb.final])
    (by norm_num) ENNReal.toReal_nonneg)
  linarith

theorem accepts (hpr : Protected p (Search.net D) e R.D B R.ξ R.q M i) (h1 : 1 ≤ B)
    (hr : IsResistance D x y Z) (hB : (p.length:ℝ)-Z ≤ B) (hn : p.length ≤ n) :
    chance (C.test D R B m n x y e (p.getVert i)) {false} ≤ R.rate/4 := by
  have hf := hb.precise.fit
  have hl := h.step_loop hb.precise hpr h1 hr hB m n hn
  have hm := miss_bind hl (hf.finalLoss_nonneg h.err_nonneg (hf.tail_nonneg m))
    (f := C.conclude D R B m) (h.step_last hb.precise hpr h1 m)
  have hc := miss_bind hm h.end_nonneg (f := decidePair (p.getVert i) (C.final D e (p.getVert i)))
    ((h.end_bound hpr.2.2.1).accept hpr h.shortest (Search.net_ok D) hf)
  have hset : ({false} : Set Bool) = {b | ¬ (b = true)} := by ext b; cases b <;> simp
  rw [hset]
  exact hc.trans hb.right

end Installed
end PathPrinting.Electrical.Dial
