module

public import PathPrinting.ShotBands

@[expose] public section
noncomputable section
namespace PathPrinting.FixedRead
open Electrical

/-- Use the supplied test on the raw reading, then reject equal vertices
using the supplied decidable equality. Decoding only specifies the law. -/
def jumpBy {V X : Type} [DecidableEq V] {G : SimpleGraph V} {P : Inventory}
    {a b c : ℕ} {T : Electrical.BandTest V Unit} {μ : PMF (Option G.edgeSet)}
    {ν : V → PMF X} (hd : FixedRead P a μ)
    (hc : FixedRead P b (Forest.uniformSymbol Bool)) (hr : ∀ v, FixedRead P c (ν v))
    (N : Flow.Net V G.edgeSet) (z w : ℝ) (m : ℕ) (decode : X → ℝ)
    (hrd : ∀ v, (ν v).map decode = T.read () v) (pass : Bool → X → Bool)
    (hp : ∀ right x, pass right x = true ↔
      let lo := if right then z+w else z-2*w; lo ≤ decode x ∧ decode x ≤ lo+w) :
    FixedRead P (2*(m*(a+(b+c)))) (T.jump N μ z w m () (fun _ => ())) := by
  let lo (right : Bool) := if right then z+w else z-2*w
  let check (right : Bool) (e : G.edgeSet) (bit : Bool) (x : X) :
      Unit ⊕ (G.edgeSet × Bool) :=
    if pass right x then .inr (e,bit) else .inl ()
  let law (right : Bool) : PMF (Unit ⊕ (G.edgeSet × Bool)) :=
    μ.bind fun
      | none => PMF.pure (.inl ())
      | some e => (Forest.uniformSymbol Bool).bind fun bit =>
          (ν (Electrical.endpoint N e bit)).map (check right e bit)
  let trial (right : Bool) : FixedRead P (a+(b+c)) (law right) := by
    unfold law
    apply hd.bind
    intro e
    cases e with
    | none => exact FixedRead.pure P (b+c) (Sum.inl () : Unit ⊕ (G.edgeSet × Bool))
    | some e =>
      exact hc.bind (fun bit => (hr (Electrical.endpoint N e bit)).map (check right e bit))
  have hlaw (right : Bool) : law right = T.trial N μ (lo right) w () := by
    unfold law BandTest.trial BandTest.report
    rw [PMF.map_bind]
    congr 1
    funext e
    cases e with
    | none =>
      rw [PMF.pure_map]
      exact congrArg (fun s : Unit => PMF.pure (Sum.inl s)) (Subsingleton.elim _ _)
    | some e =>
      rw [PMF.map_bind]
      dsimp only
      congr 1
      funext bit
      rw [← hrd (Electrical.endpoint N e bit)]
      simp only [PMF.map_comp]
      congr 1
      funext x
      have hx : pass right x = true ↔ lo right ≤ decode x ∧ decode x ≤ lo right+w :=
        hp right x
      by_cases h : lo right ≤ decode x ∧ decode x ≤ lo right+w
      · simp only [check, Function.comp_apply, BandTest.decideAt, ite_eq_left h,
          ite_eq_left (hx.mpr h)]
      · simp only [check, Function.comp_apply, BandTest.decideAt, ite_eq_right h,
          ite_eq_right (fun h' => h (hx.mp h'))]
  let select (right : Bool) : FixedRead P (m*(a+(b+c))) (T.select N μ (lo right) w m ()) :=
    FixedRead.firstReturn (fun s => by cases s; rw [← hlaw right]; exact trial right) m ()
  let pair : FixedRead P (m*(a+(b+c)) + m*(a+(b+c)))
      (Confidence.pairTry (T.select N μ (z-2*w) w m ())
        (fun _ => T.select N μ (z+w) w m ())) := by
    unfold Confidence.pairTry
    apply (select false).bind
    intro u
    cases u with
    | none => exact FixedRead.pure P (m*(a+(b+c))) none
    | some u => exact (select true).map (fun v => v.map (fun v => (u,v)))
  let finish (uv : (G.edgeSet × Bool) × (G.edgeSet × Bool)) : Option (V × V) :=
    let u := BandTest.vertex N uv.1
    let v := BandTest.vertex N uv.2
    if u = v then none else some (u,v)
  have hfinish : finish = BandTest.finish N := by
    funext uv
    by_cases h : BandTest.vertex N uv.1 = BandTest.vertex N uv.2 <;>
      simp [finish, BandTest.finish, h]
  rw [BandTest.jump, two_mul, ← hfinish]
  exact pair.map (fun uv => uv.bind finish)

end PathPrinting.FixedRead
