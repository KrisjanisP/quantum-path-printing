module

public import PathPrinting.ArborProtectedSuite
public import PathPrinting.ArborHaloBank

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

set_option synthInstance.maxSize 2048
variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {A T Z : Type} [Fintype A] [DecidableEq A] [Fintype Z]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {R : Rig s t ha D} {hr : G.Reachable s t} {hne : s ≠ t} {hD : D ≤ population n}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {price : ℕ → ℝ} {δ : ℝ}

abbrev Studio (Z : Type) (q d : ℕ) (hne : s ≠ t) (S : Console s t ha D)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
    (m : Scratch (digits n)) (K M : ℕ) :=
  Workshop Z q hne S B O m K M × Halo.Bank (population n) (Nat.clog 2 D) q d r l

theorem Protected.studio {L : Ingress.Leads P C} (v : Protected R hr hne hD price δ L O)
    (m : Scratch (digits n)) {K M : ℕ} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)
    {q d : ℕ} (hp : Nat.clog 2 D + q ≤ 27*digits n) (hd : d ≤ 27*digits n) :
    Fintype.card (Studio Z q d hne R.console B O m K M) ≤
      2^((activeWidth a+1370+2*a+4*l)*digits n + 2*(r*(l+1))) := by
  have hu : 22 ≤ digits n := by omega
  have hq : q ≤ 27*digits n := by omega
  unfold Studio
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul (v.space m K M hk hm q hq)
    (Halo.card_bank (population n) (Nat.clog 2 D) q d r l hu hd hp)).trans ?_
  rw [← pow_add]
  apply le_of_eq
  congr 1
  ring

private theorem panel_live_size {u p d : ℕ} (J : Panel n u p d)
    (hp : p ≤ 27*u) (hd : d ≤ 27*u) : p + Ingress.cells J ≤ 27*u := by
  cases J with
  | idle => simpa only [Ingress.cells,Nat.add_zero] using hp
  | live q pins =>
    simp only [Ingress.cells]
    omega

theorem Line.live_size {X : Type} (J : Line n a X) (hD : D ≤ population n)
    (hn : 0 < n) (ha : a+22 ≤ digits n) (h : J.Ready) :
    Nat.clog 2 D + Ingress.cells (J.decode D hn ha h).panel ≤ 27*digits n := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have hp' : Nat.clog 2 D ≤ 27*digits n := by omega
  exact panel_live_size (J.decode D hn ha h).panel hp' (J.span_le hD ha h _)

end PathPrinting.Forest.Arbor
