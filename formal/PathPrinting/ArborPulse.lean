module

public import PathPrinting.BitReuse
public import PathPrinting.PhysicalBond

@[expose] public section
namespace PathPrinting.Bits

/-- One word overwritten at each squaring. Do not unfold the two
occurrences of the preceding power as separate recursive calls. -/
def immediate.roll {b : ℕ} (s : ClockIn b) (i : ℕ) : BitVec (width b) :=
  (fun x : BitVec (width b) => (x*x) >>> b)^[i] (initPower b s)

theorem immediate.roll_eq {b : ℕ} (s : ClockIn b) (i : ℕ) :
    immediate.roll s i = power b i s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold immediate.roll at *
    rw [Function.iterate_succ_apply',ih]
    rfl

def immediate.line {b : ℕ} (s : ClockIn b) (i : ℕ) : Line 7 (width b) :=
  let x := immediate.roll s i
  let y := (x <<< b) / (base b + x)
  fun p => ⟨.const (encode 7 [clock b,fun _ => y] s p), .const false, .const false,
    fun a _ _ => a⟩

theorem immediate.line_eq {b : ℕ} (s : ClockIn b) (i : ℕ) :
    immediate.line s i = fun p => ⟨.const (encode 7 [clock b,threshold b i] s p),
      .const false,.const false,fun a _ _ => a⟩ := by
  funext ⟨j,k⟩
  unfold immediate.line
  rw [immediate.roll_eq]
  fin_cases j <;> rfl

def immediate.phases {b : ℕ} (s : ClockIn b) : (k : ℕ) → Chain b k
  | 0 => .nil
  | i+1 => .next ⟨(immediate.line s i).issue true, false⟩ (immediate.phases s i)

/-- For a known clock, write each stage's words into the false buffer
in descending order, without reading either buffer's previous contents. -/
def immediate {b : ℕ} (s : ClockIn b) (k : ℕ) : Driver b k :=
  ⟨[], immediate.phases s k⟩

theorem immediate_cost {b : ℕ} (s : ClockIn b) (k : ℕ) :
    (immediate s k).cost = k*(7*width b) := by
  simp only [Driver.cost, immediate, List.length_nil, Nat.zero_add]
  induction k with
  | zero => rw [immediate.phases, Chain.cost, Nat.zero_mul]
  | succ i ih =>
    rw [immediate.phases, Chain.cost]
    change ((immediate.line s i).issue true).length + (immediate.phases s i).cost = _
    rw [Line.issue_length, ih, Nat.succ_mul i (7*width b), Nat.add_comm (7*width b)]

private theorem immediate_read {b : ℕ} (s : ClockIn b) (i : ℕ) (m : Memory b) :
    (wordAt (((immediate.line s i).issue true).run m false) 1).toNat =
      Comparison.integerThreshold b s.val i := by
  have hr : ((immediate.line s i).issue true).run m false =
      encode 7 [clock b,threshold b i] s := by
    have he := Line.issue_run (immediate.line s i) true m
    rw [immediate.line_eq] at he ⊢
    exact he
  have hw : wordAt (encode 7 [clock b,threshold b i] s) 1 = threshold b i s :=
    wordAt_encode (j := 1) (by decide) (by simp) s
  rw [hr, hw, threshold_val]

theorem immediate_evolve {b : ℕ} (s : ClockIn b) (k : ℕ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (U : H →L[ℝ] H) (m : Memory b) :
    (immediate s k).evolve U m = Comparison.circuit b (1-1/(s.val:ℝ)) U k := by
  change (immediate.phases s k).evolve U m = _
  induction k generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [immediate.phases, Chain.evolve, Comparison.circuit]
    rw [immediate_read s i m, Comparison.integerThreshold_eq _ _ s.property.1, ih]

private theorem immediate_wired {b k W : ℕ} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (s : ClockIn b)
    (h : width b ≤ W) (U : H →L[ℝ] H) (m : Duo 7 W)
    (x : Bool → Comparison.Wave b k H) :
    ((immediate s k).wired h U m).2.2 (Ripple.pack x) =
      Ripple.pack (Ripple.enabled ((immediate s k).evolve U (view h m)) x) := by
  change ((immediate.phases s k).wired h U m).2.2 (Ripple.pack x) =
    Ripple.pack (Ripple.enabled ((immediate.phases s k).evolve U (view h m)) x)
  induction k generalizing m with
  | zero =>
    change Ripple.pack x = Ripple.pack (Ripple.enabled LinearMap.id x)
    congr 1
    funext e
    simp [Ripple.enabled]
  | succ i ih =>
    let c := (immediate.line s i).issue true
    have hv : view h ((c.wide h).run m) = c.run (view h m) := c.wide_run h m
    have hlt : (wordAt (view h ((c.wide h).run m) false) 1).toNat < 2^b := by
      rw [hv, immediate_read s i (view h m)]
      exact Comparison.integerThreshold_lt b s.val i
    unfold c at hlt hv
    simp only [immediate.phases, Chain.wired, Ripple.enter_eq hlt, ih]
    rw [Ripple.leave_eq, Chain.evolve, hv]

/-- The immediate writes give the comparison register map for every initial
workspace and input amplitude vector. -/
theorem immediate_fire {b k W : ℕ} {I : Type} [Fintype I] (s : ClockIn b)
    (h : width b ≤ W) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (m : Duo 7 W) (v : Slots.Ancillas b k × I → ℝ) :
    (immediate s k).fire h U m v = Ripple.inject (Ripple.embed b k I)
      (Comparison.registerMap b k (1-1/(s.val:ℝ)) U v) := by
  rw [Driver.fire, Ripple.expand, immediate_wired, immediate_evolve,
    ← Ripple.flatten_expand, Ripple.expand]
  congr 2
  funext e
  cases e <;> simp [Ripple.enabled, Comparison.registerMap, LinearEquiv.conj_apply_apply]

end PathPrinting.Bits

namespace PathPrinting.Physical
open Slots Comparison

theorem Tracks.immediate {I J : Type} [Fintype I] [Fintype J] {b k W : ℕ}
    {e : I ↪ J} {U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I}
    {Y : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J} {v : EuclideanSpace ℝ I}
    (h : Tracks e U Y v) (s : Bits.ClockIn b)
    (hw : Bits.width b ≤ W) (m : Bits.Duo 7 W) :
    (Bits.immediate s k).fire hw Y m (input b k (place e v)) =
      Ripple.inject (framed b k e) (registerMap b k (1-1/(s.val:ℝ)) U (input b k v)) := by
  rw [Bits.immediate_fire,h.register,Ripple.inject_trans]
  rfl

end PathPrinting.Physical
