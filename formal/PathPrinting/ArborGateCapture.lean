module

public import PathPrinting.ArborGateLift
public import PathPrinting.ArborAlive

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {X G Z V I J K L : Type}

def single : Bool ≃ Bits Unit :=
  ⟨fun b _ => b,fun z => z (),fun _ => rfl,fun _ => by funext ⟨⟩; rfl⟩

def join (a : Z ≃ Bits J) (b : V ≃ Bits L) : Z × V ≃ Bits (J ⊕ L) where
  toFun z := glue (a z.1) (b z.2)
  invFun v := (a.symm (v ∘ Sum.inl),b.symm (v ∘ Sum.inr))
  left_inv z := Prod.ext (a.symm_apply_apply _) (b.symm_apply_apply _)
  right_inv v := by
    dsimp only
    rw [a.apply_symm_apply,b.apply_symm_apply]
    funext j
    cases j <;> rfl

def rows (K : Type) (a : Z ≃ Bits J) : (K → Z) ≃ Bits (K × J) :=
  (Equiv.piCongrRight fun _ : K => a).trans (Equiv.curry K J Bool).symm

def output (p : Probe I J) : Gate I (J ⊕ Unit) where
  dst := .inr ()
  probe := p.mount (left I J Unit)
  safe k := by
    change (left I J Unit).wire (p.tap k) ≠ _
    cases p.tap k <;> simp [Place.wire,left]

variable [DecidableEq J]

theorem output_act (x : Bits I) (p : Probe I J) (z : Bits J) (b : Bool) :
    (output p).act x (glue z (single b)) = glue z (single (b ^^ p.value x z)) := by
  have he := (left_fits (J := J) x (single b)).probe z p
  unfold Gate.act output
  dsimp only
  rw [he]
  funext j
  rcases j with i | ⟨⟩
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_self]
    rfl

/-- Every gate in a preparation has a physical target. The output XOR
has to use the same fixed-size alphabet, even on dirty work registers. -/
structure Circuit (f : Halo.Test X G Z) (input : X → Bits I) (bank : Z ≃ Bits J) where
  gate : G → Gate I J
  flag : Probe I J
  acts : ∀ x g z, (gate g).act (input x) (bank z) = bank (f.act x g z)
  reads : ∀ x z, flag.value (input x) (bank z) = f.flag z

namespace Circuit
variable {f : Halo.Test X G Z} {input : X → Bits I} {bank : Z ≃ Bits J}
  (c : Circuit f input bank)

def forward : List (Gate I (J ⊕ Unit)) := f.gates.map fun g => (c.gate g).mount (left I J Unit)

def code := c.forward ++ [output c.flag] ++ c.forward.reverse

theorem length : c.code.length = f.cost := by
  simp only [code,forward,Halo.Test.cost,List.length_append,List.length_reverse,List.length_map,
    List.length_cons,List.length_nil]

theorem forward_act (x : X) (z : Z) (b : Bool) :
    run (input x) c.forward (glue (bank z) (single b)) =
      glue (bank (Blocks.Triad.sweep f.act x f.gates z)) (single b) := by
  apply Blocks.Triad.sweep_map Gate.act (input x) (fun g => (c.gate g).mount (left I J Unit))
    (f.act x) (fun w => glue (bank w) (single b)) _ f.gates z
  intro g w
  rw [(left_fits (J := J) (input x) (single b)).act,c.acts]

theorem capture (x : X) (z : Z) (b : Bool) :
    run (input x) c.code (join bank single (z,b)) =
      join bank single (f.capture x z b) := by
  rw [f.capture_eq]
  let t := Blocks.Triad.sweep f.act x f.gates z
  change run _ _ (glue (bank z) (single b)) = glue (bank z) (single (b ^^ f.flag t))
  rw [code,run_append,run_append,c.forward_act]
  change run _ _ ((output c.flag).act _ (glue (bank t) (single b))) = _
  rw [output_act,c.reads]
  have e := c.forward_act x z (b ^^ f.flag t)
  change run (input x) c.forward _ = glue (bank t) _ at e
  rw [← e,run_reverse]

/-- The permutation acts by pullback on all amplitudes, with no clean
state restriction. Thus it can replace either half of a sandwich. -/
def wave (t : K → X) (v : K → Z → Bool → ℝ) : K → Z → Bool → ℝ :=
  fun i z b =>
    let e := join bank single
    let y := e.symm (run (input (t i)) c.code (e (z,b)))
    v i y.1 y.2

theorem wave_eq (t : K → X) (v : K → Z → Bool → ℝ) : c.wave t v = f.toggle t v := by
  funext i z b
  simp only [wave,c.capture,Equiv.symm_apply_apply,Halo.Test.toggle]

theorem sandwich [DecidableEq Z] (t : K → X) {U : Bool → (K → ℝ) → K → ℝ}
    (h : Halo.Test.Respects (fun i => f.bit (t i)) U) (hz : ∀ b i, U b (fun _ => 0) i = 0)
    (x : K → ℝ) :
    c.wave t (Halo.Test.usingBit U (c.wave t (Halo.Test.lift f.seed false x))) =
      Halo.Test.lift f.seed false (fun i => U (f.bit (t i)) x i) := by
  rw [c.wave_eq,c.wave_eq]
  exact f.sandwich t h hz x

end Circuit
end PathPrinting.Physical.LocalBit
