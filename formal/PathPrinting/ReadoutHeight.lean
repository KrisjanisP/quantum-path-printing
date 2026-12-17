module

public import PathPrinting.ReadoutLaw
public import PathPrinting.ReadingRoom

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Schedule Terminal
variable {V X : Type} [Fintype V] {G F : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X} {A : Search F}

def WalkReadout.Small (L : WalkReadout V X) (c : V → ℕ) (u : ℕ) :=
  L.c = c ∧ Fintype.card L.A ≤ 2 ∧ L.prec ≤ 17 ∧ L.h ≤ 2^(21*u)

theorem Site.size_room (l : Site (scheme p u (a+5)) c A) (ht : u ≤ 8*Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    16*A.H ≤ 2^(21*Nat.clog 2 (Fintype.card V)) := by
  have hb := (l.room ht ha).1
  change 2^4 * 2^A.b ≤ _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace ClockReading

/-- In particular, the layout height of an edge draw is dyadic, and
the second signal test can use an additional factor of four. -/
theorem small (z : ClockReading p (a+5) c T X μ w)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    z.readout.Small c (Nat.clog 2 (Fintype.card V)) := by
  cases z with
  | scale i j =>
    obtain ⟨_,_,_,_,_,hs,_,_⟩ := scheme_window p 0 (a+2) (Nat.zero_le _) (by omega)
    have hi : i.val ≤ scaleCap (Fintype.card V) := Nat.le_of_lt_succ i.isLt
    exact ⟨rfl,le_of_eq Fintype.card_bool,(by decide : 10 ≤ 17),
      Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val ≤ 21*Nat.clog 2 (Fintype.card V) by omega)⟩
  | root u σ j _ =>
    refine ⟨rfl,le_of_eq Fintype.card_bool,(by decide : 10 ≤ 17),?_⟩
    change u ≤ 8*Fintype.card V at ht
    apply ht.trans
    have hn := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)
    apply (Nat.mul_le_mul_left 8 hn).trans
    change 2^3 * 2^_ ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | @test u F A l i =>
    have hh := l.size_room ht ha
    have hh' : A.H ≤ 2^(21*Nat.clog 2 (Fintype.card V)) := by omega
    rcases i with t | ⟨i,⟨e,x,y⟩ | ⟨j,f,x,y⟩⟩
    · exact ⟨l.capacity,(by decide : Fintype.card Unit ≤ 2),(by decide : 11 ≤ 17),hh'⟩
    · exact ⟨l.capacity,(by decide : Fintype.card Unit ≤ 2),(by decide : 11 ≤ 17),hh'⟩
    · exact ⟨l.capacity,le_of_eq Fintype.card_bool,le_rfl,(A.size_bounds j f).2.trans hh⟩
  | @label u F A l q i _ =>
    have hh := l.size_room ht ha
    have hh' : A.H ≤ 2^(21*Nat.clog 2 (Fintype.card V)) := by omega
    rcases i with t | ⟨i,j⟩ <;>
      exact ⟨l.capacity,(by decide : Fintype.card Unit ≤ 2),(by decide : 11 ≤ 17),hh'⟩
  | @edge u F A l i =>
    have hh := l.size_room ht ha
    exact ⟨l.capacity,le_of_eq Fintype.card_bool,le_rfl,(A.size_bounds i.2.1 false).2.trans hh⟩

end ClockReading
end PathPrinting.Forest
