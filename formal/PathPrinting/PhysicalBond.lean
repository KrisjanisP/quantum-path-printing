module

public import PathPrinting.Actuation
public import PathPrinting.WireAmplitude

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Comparison Slots
variable {I J : Type} [Fintype I] [Fintype J] {b k W : ℕ}

def keep (b k : ℕ) (e : I ↪ J) : Ancillas b k × I ↪ Ancillas b k × J :=
  (Function.Embedding.refl _).prodMap e

def framed (b k : ℕ) (e : I ↪ J) :=
  (keep b k e).trans (Ripple.embed b k J)

/-- Every failure sector evolves in the same embedding. The fixed-vector
alternative requires only the prescribed initial slot vector. -/
theorem Tracks.register {e : I ↪ J} {U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I}
    {Y : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J} {v : EuclideanSpace ℝ I}
    (h : Tracks e U Y v) (b k : ℕ) (z : ℝ) :
    registerMap b k z Y (input b k (place e v)) =
      Ripple.inject (keep b k e) (registerMap b k z U (input b k v)) := by
  funext ⟨⟨f,j⟩,y⟩
  rw [registerMap_input,h.run]
  by_cases hy : ∃ i, e i = y
  · obtain ⟨i,rfl⟩ := hy
    change Ripple.inject e _ (e i) = Ripple.inject _ _ (keep b k e ((f,j),i))
    rw [Ripple.inject_apply,Ripple.inject_apply,registerMap_input]
  · change Ripple.inject e _ y = _
    rw [Ripple.inject_outside _ _ _ hy,Ripple.inject_outside]
    rintro ⟨x,hx⟩
    exact hy ⟨x.2,congrArg Prod.snd hx⟩

theorem Tracks.fire {e : I ↪ J} {U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I}
    {Y : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J} {v : EuclideanSpace ℝ I}
    (h : Tracks e U Y v) {d : Bits.Driver b k} {s : Bits.ClockIn b}
    (hd : d.Valid s) (hw : Bits.width b ≤ W) (m : Bits.Duo 7 W) :
    d.fire hw Y m (input b k (place e v)) =
      Ripple.inject (framed b k e) (registerMap b k (1-1/(s.val:ℝ)) U (input b k v)) := by
  rw [hd.fire_eq,h.register,Ripple.inject_trans]
  rfl

end PathPrinting.Physical
