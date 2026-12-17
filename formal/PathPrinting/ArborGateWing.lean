module

public import PathPrinting.ArborGatePins
public import PathPrinting.ArborGateRun
public import PathPrinting.ArborSweepBit

@[expose] public section
namespace PathPrinting.Physical.LocalBit

def wingForward (r k : ℕ) : List (Gate (Unit ⊕ Fin r) (Rail (r+1) ⊕ Unit)) :=
  (rangeCircuit r k).forward.map (fun g => g.mount (feed _ (fun i => some (.inr i))))

def wingOutput (r : ℕ) : Gate (Unit ⊕ Fin r) (Rail (r+1) ⊕ Unit) :=
  Gate.binary (.inr ()) (.input (.inl ())) (.work (.inl (.inr ())))
    (fun branch flag => !branch && flag) (by simp) (by simp)

/-- In the long branch the output gate is disabled and the preparation cancels. -/
def wingCode (p q : ℕ) : List (Gate (Unit ⊕ Fin (p+q)) (Rail (p+q+1) ⊕ Unit)) :=
  let c := wingForward (p+q) (2^p)
  c ++ [wingOutput (p+q)] ++ c.reverse

theorem wingCode_length (p q : ℕ) : (wingCode p q).length = 4*(p+q)+7 := by
  have h := range_length (p+q) (2^p)
  simpa only [wingCode, wingForward, Circuit.code, List.length_append, List.length_reverse,
    List.length_map, List.length_cons, List.length_nil] using h

private theorem wingForward_act {r : ℕ} (k : ℕ) (i : Fin (2^r)) (a : Bool)
    (s : Blocks.Triad.Hear (r+1)) (b : Bool) :
    run (glue (single a) (binaryWord i)) (wingForward r k) (glue (rail _ s) (single b)) =
      glue (rail _ (Blocks.Triad.sweep (Halo.below r k).act i (Halo.below r k).gates s))
        (single b) := by
  exact (route_run Sum.inr (glue (single a) (binaryWord i)) (rangeCircuit r k).forward
    (glue (rail _ s) (single b))).trans ((rangeCircuit r k).forward_act i s b)

private theorem wingOutput_act {r : ℕ} (i : Fin (2^r)) (a : Bool)
    (s : Blocks.Triad.Hear (r+1)) (b : Bool) :
    (wingOutput r).act (glue (single a) (binaryWord i)) (glue (rail _ s) (single b)) =
      glue (rail _ s) (single (b ^^ (!a && s.2))) := by
  rw [wingOutput, Gate.binary_act]
  funext j
  rcases j with j | ⟨⟩
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_self]
    rfl

theorem wingCode_run (p q : ℕ) (i : Fin (2^(p+q))) (a : Bool) (z : Halo.Wing p q) :
    run (glue (single a) (binaryWord i)) (wingCode p q) (join (rail _) single z) =
      join (rail _) single (if a then z else (Halo.below (p+q) (2^p)).capture i z.1 z.2) := by
  obtain ⟨s,b⟩ := z
  let r := p+q
  let k := 2^p
  let t := Blocks.Triad.sweep (Halo.below r k).act i (Halo.below r k).gates s
  change run _ _ (glue (rail _ s) (single b)) = _
  rw [wingCode, run_append, run_append, wingForward_act]
  change run _ (wingForward r k).reverse
    ((wingOutput r).act (glue (single a) (binaryWord i)) (glue (rail _ t) (single b))) = _
  rw [wingOutput_act, ← wingForward_act k i a s (b ^^ (!a && t.2)), run_reverse]
  cases a
  · rw [ite_eq_right Bool.false_ne_true, Halo.Test.capture_eq]
    change glue (rail _ s) (single (b ^^ (true && t.2))) = glue (rail _ s) (single (b ^^ t.2))
    rfl
  · simp only [Bool.not_true, Bool.false_and, Bool.xor_false, ite_true]
    rfl

def wingPullback (p q : ℕ) (x : Halo.Aisle p q → Halo.Wing p q → ℝ) :
    Halo.Aisle p q → Halo.Wing p q → ℝ :=
  fun (a,i) z =>
    let e := join (rail (p+q+1)) single
    x (a,i) (e.symm (run (glue (single a) (binaryWord i)) (wingCode p q) (e z)))

theorem wingPullback_apply (p q : ℕ) (x : Halo.Aisle p q → Halo.Wing p q → ℝ)
    (i : Fin (2^(p+q))) (a : Bool) (z : Halo.Wing p q) :
    wingPullback p q x (a,i) z =
      x (a,i) (if a then z else (Halo.below (p+q) (2^p)).capture i z.1 z.2) := by
  simp only [wingPullback, wingCode_run, Equiv.symm_apply_apply]

noncomputable def gateWing (p q : ℕ) (x : Halo.Aisle p q → Halo.Wing p q → ℝ) :
    Halo.Aisle p q → Halo.Wing p q → ℝ :=
  let t := wingPullback p q x
  wingPullback p q (fun
    | (false,i), z => Halo.stripe p q z.2 (fun j => t (false,j) z) i
    | (true,i), z => Comparison.serialH (p+q) (fun j => t (true,j) z) i)

theorem gateWing_eq (p q : ℕ) : gateWing p q = Halo.wing p q := by
  funext x ⟨a,i⟩ ⟨s,b⟩
  cases a <;>
    simp [gateWing, wingPullback_apply, Halo.wing, Halo.Test.toggle, Halo.Test.usingBit]

end PathPrinting.Physical.LocalBit
