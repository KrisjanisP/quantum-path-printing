module

public import PathPrinting.ArborGateSplit

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {I J : Type}

/-- Choose between two placements of a two-tap operation. The orientation
and both pairs of taps fit in one instruction without an extra work bit. -/
def mux (c : Source I J) (g : Bool → Gate I J) (hd : ∀ b, (g b).dst = (g false).dst)
    (hc : c ≠ .work (g false).dst) : Gate I J where
  dst := (g false).dst
  probe :=
    ⟨![c,(g false).probe.tap 0,(g false).probe.tap 1,(g true).probe.tap 0,(g true).probe.tap 1],
      fun y => if y 0 then (g true).probe.table (fun k => if k = 0 then y 3 else y 4)
        else (g false).probe.table (fun k => if k = 0 then y 1 else y 2)⟩
  safe k := by
    have h (b : Bool) (i : Fin 5) : (g b).probe.tap i ≠ .work (g false).dst :=
      (hd b) ▸ (g b).safe i
    fin_cases k
    · exact hc
    · exact h false 0
    · exact h false 1
    · exact h true 0
    · exact h true 1

theorem Gate.Dual.value {g : Gate I J} (h : g.Dual) (x : Bits I) (z : Bits J) :
    g.probe.value x z = g.probe.table
      (fun i => if i = 0 then (g.probe.tap 0).get x z else (g.probe.tap 1).get x z) := by
  apply congrArg g.probe.table
  funext k
  rw [h k]
  split <;> rfl

theorem mux_act [DecidableEq J] (x : Bits I) (z : Bits J) (c : Source I J)
    (g : Bool → Gate I J) (hd : ∀ b, (g b).dst = (g false).dst)
    (hc : c ≠ .work (g false).dst) (hg : ∀ b, (g b).Dual) :
    (mux c g hd hc).act x z = (g (c.get x z)).act x z := by
  have e : (mux c g hd hc).probe.value x z = (g (c.get x z)).probe.value x z := by
    rw [(hg _).value]
    change (if c.get x z then (g true).probe.table
        (fun k => if k = 0 then ((g true).probe.tap 0).get x z else ((g true).probe.tap 1).get x z)
      else (g false).probe.table
        (fun k => if k = 0 then ((g false).probe.tap 0).get x z else ((g false).probe.tap 1).get x z)) = _
    cases c.get x z <;> rfl
  rw [Gate.act,Gate.act,e,hd (c.get x z)]
  rfl

end PathPrinting.Physical.LocalBit
