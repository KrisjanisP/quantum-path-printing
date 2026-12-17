module

public import PathPrinting.MaskLight
public import PathPrinting.MaskOrders
public import PathPrinting.MaskPair

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Electrical Paid

/-- Public parameters. j layers are used before the crossing and l
additional layers afterwards. d is the vertex width, m the time width. -/
structure Plan where
  j : ℕ
  l : ℕ
  m : ℕ
  d : ℕ
  w : ℕ
  N : ℕ
  J : ℕ
  L : ℕ
  K : ℕ
  H : ℕ

abbrev Mask (n q : ℕ) := (Fin q → Bool) → Sym2 (Fin n) → Bool

namespace Plan
variable {n q : ℕ} [NeZero n] {P : Plan} {G : SimpleGraph (Fin n)} {x y : Fin n}
    {b : Mask n q} {r ν δ : ℝ} {a B X Y R : ℕ}

def roll (P : Plan) (b : Mask n q) :
    Roll (Fin n) (Fin P.j → Fin q → Bool) (Fin P.l → Fin q → Bool) where
  first := draw P.j q
  more := draw P.l q
  old := deck b P.m P.d
  fresh := fun u v => deck b P.m P.d (Fin.append u v)
  decode := unpack n P.d
  d := P.m+P.d+P.d
  n := P.N
  w := P.w
  J := P.J
  L := P.L
  K := P.K
  H := P.H

omit [NeZero n] in
structure Sized (P : Plan) (n a : ℕ) (r ν : ℝ) (B X Y R : ℕ) : Prop where
  label : n ≤ 2^P.d
  fits : P.j+P.l < 2^P.m
  drift : 8*(P.j+P.l:ℕ)*ν ≤ 1
  sparse : (1-r+ν)*(3*P.w+1:ℝ) ≤ 1/2
  early : 1 ≤ r^P.j*X
  late : 1 ≤ r^(P.j+P.l)*Y
  clock : limit P.j a P.w X P.J ≤ P.L
  backup : (P.w+1)*(2*(128*P.L)) ≤ P.K
  light : (slack P.j a:ℝ)+2*r^P.j*((P.w+1)*(2*(128*P.L)):ℕ) ≤ B
  detour : limit (P.j+P.l) a P.w Y ((P.w+1)*(2*P.K)) ≤ R
  frame : limit (P.j+P.l) a P.w Y (P.L+R) ≤ P.H
  large : R ≤ P.H
  first : height P.j a P.w ≤ P.N
  final : height (P.j+P.l) a P.w ≤ P.N

omit [NeZero n] in
theorem Sized.old_drift (s : P.Sized n a r ν B X Y R) (hv : 0 ≤ ν) : 8*P.j*ν ≤ 1 :=
  le_trans (by gcongr; exact Nat.le_add_right _ _) s.drift

omit [NeZero n] in
theorem Sized.old_fits (s : P.Sized n a r ν B X Y R) : P.j < 2^P.m :=
  (Nat.le_add_right _ _).trans_lt s.fits

theorem Sized.extends_all (s : P.Sized n a r ν B X Y R) (b : Mask n q) :
    ∀ u v, Extends ((P.roll b).old u) ((P.roll b).fresh u v) :=
  fun u v => deck_extends b u v s.fits s.label

/-- Both order events are now consequences of one layer law and
numeric inequalities. In the first event the pair is fixed. -/
theorem Sized.start (s : P.Sized n a r ν B X Y R) (h : Layer b r ν δ a)
    (hw : Bounded (core G x y) P.w) (hj : Near G x y P.J) :
    Meets (P.roll b).first ((P.roll b).Start G x y) (P.j*q:ℕ) (allRisk n P.w P.j δ) := by
  apply draw_meets
  apply le_trans _ (h.first hw hj (s.old_drift h.rel) s.sparse s.old_fits s.label s.early
    s.clock s.first)
  exact chance_mono fun z hz hg => hz ⟨deck_fits _ _ s.label _,hg⟩

theorem Sized.final_risk (s : P.Sized n a r ν B X Y R) (h : Layer b r ν δ a)
    (hw : Bounded (core G x y) P.w) :
    Confidence.miss (seeds (P.roll b).first (P.roll b).more) ((P.roll b).Final G x y R) ≤
      enlargedRisk n P.w (P.j+P.l) δ := by
  let valid (z : Fin (P.j+P.l) → Fin q → Bool) :=
    Limits G ((deck b P.m P.d z).graph G) x y (deck b P.m P.d z).key
      P.L ((P.w+1)*(2*P.K)) R P.H P.N
  have hl : SeedWalk.chance {z | ¬ valid z} ≤ enlargedRisk n P.w (P.j+P.l) δ :=
    h.limits hw s.drift s.sparse s.fits s.label s.late s.detour s.frame s.large s.final
  rw [← pair_risk valid] at hl
  apply le_trans _ hl
  apply Confidence.chance_mono
  rintro ⟨u,v⟩ hbad hgood
  exact hbad ⟨s.extends_all b u v,deck_fits _ _ s.label _,hgood⟩

end Plan
end PathPrinting.Blocks.Thin
