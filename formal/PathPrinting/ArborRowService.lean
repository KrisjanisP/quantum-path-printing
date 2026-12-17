module

public import PathPrinting.ArborGateSession

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n a D r l : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}
  {R : Rig s t ha D} {hne : s ≠ t} {hD : D ≤ population n}
  {price : ℕ → ℝ} {δ : ℝ} {A T Z M X : Type}
  [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq M]
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} {H : Harness L M}
  (W : Word (digits n+Nat.clog 2 D) → Word r)

/-- Two gates surrounding each turn compute and erase its enable. -/
def Order.pairOps : Order n a X → ℕ
  | .save _ | .flip => 0
  | .walk J => 2*(2^J.stages - 1)

omit [Fintype A] [DecidableEq A] [Fintype Z] in
theorem Order.pairOps_le (H : Harness L M) (s : Fin n) (ha : a+22 ≤ digits n)
    (o : Order n a X) (h : o.Ready) (v : o.Stock) :
    o.pairOps ≤ (o.instrument H W s ha h v).1.extra.2 := by
  rw [o.instrument_eq H W ha (fun _ _ => false) h v]
  cases o with
  | save | flip => exact Nat.zero_le _
  | walk J =>
    simp only [pairOps,bitRead,Event.extra,Front.bitReserve,Ripple.total]
    omega

local notation "j" => 5*turnFactor n a D r l

/-- The proof observer reads the emitted event and its write count together.
All numeric bounds below refer to the instrumented station tariffs. -/
structure Serial (R : Rig s t ha D) (hr : G.Reachable s t) (hne : s ≠ t)
    (hD : D ≤ population n) (price : ℕ → ℝ) (δ : ℝ)
    (H : Harness L M) (O : A → Word r) : Prop where
  base : Mounted R hr hne hD price δ H O
  indexed : R.engine = Bits.immediate.indexed
  run : ∀ W : Word (digits n+Nat.clog 2 D) → Word r, (∀ x, W (P.address x) = O x) →
    Feed.Normal (serialFeed H W hne ha) ∧
    (∀ g K (hk : K ≤ population n) V (hm : V ≤ 2*(population n)^2),
      let U := Terminal.volume G s (seats n D)
      U ≤ V → RestoredRun hr ha D l K V j
        (fun i => powerRate (population n) * Real.sqrt ((i:ℝ)*U))
        (logPrice (population n) * Real.sqrt ((K:ℝ)*V)) δ
        (serialMeter H W hne ha R g hk hm)) ∧
    (∀ g K (hk : K ≤ population n),
      RestoredRun hr ha D l K (2*D*population n) j price (price K) δ
        (serialMeter H W hne ha R g hk (mass_room hD))) ∧
    ∀ {X : Type} (o : Order n a X) (h : o.Ready) (v : o.Stock),
      let z := o.instrument H W s ha h v
      o.wrapperOps M P s ha h ≤ 2*(digits n+Nat.clog 2 D)*z.1.extra.2 ∧
      o.pairOps ≤ z.1.extra.2 ∧ z.2 ≤ pencil (digits n)*o.wordTicks ∧
      o.blankOps ≤ blankRate n ∧ Nat.card o.Stock ≤ 2^(880*digits n)

theorem Mounted.serial (p : Mounted R hr hne hD price δ H O)
    (he : R.engine = Bits.immediate.indexed) : Serial R hr hne hD price δ H O := by
  refine ⟨p,he,?_⟩
  intro W hw
  let m : Scratch (digits n) := fun _ _ => false
  obtain ⟨h,hwrapper⟩ := p.run W hw m
  rw [← serialFeed_eq H W hne ha m] at h
  refine ⟨h.normal,?_,?_,?_⟩
  · intro g K hk V hm U hv
    rw [serialMeter_eq H W hne ha R he]
    exact h.volume _ g K hk V hm hv
  · intro g K hk
    rw [serialMeter_eq H W hne ha R he]
    exact h.fixed _ g K hk
  · intro X o ho v z
    refine ⟨?_,o.pairOps_le W H s ha ho v,o.instrument_bounds H W ha s ho v⟩
    dsimp only [z]
    rw [o.instrument_eq H W ha m ho v]
    exact hwrapper o ho

end PathPrinting.Forest.Arbor
