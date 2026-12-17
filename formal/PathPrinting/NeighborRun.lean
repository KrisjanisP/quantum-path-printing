module

public import PathPrinting.NeighborNode

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Slots Paid

variable {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A K : ℕ} {α M : ℝ} {c : V → ℕ} {P : Settings} {B : Bank V c}

namespace Settings

def slotWriter (P : Settings) (B : Bank V c) (r : ℕ) (G : SimpleGraph V)
    (b A : ℕ) (α : ℝ) :=
  Stream.step (P.askSlots B r G b A α) (P.heightCap (Fintype.card V))

def slotLaw (P : Settings) (B : Bank V c) (r : ℕ) (G : SimpleGraph V)
    (b A : ℕ) (α : ℝ) (s t : V) (K : ℕ) (M : ℝ) :=
  let N := Fintype.card V
  (P.slotWriter B r G b A α).limited (P.fuel b α N) (P.start s t)
    ⌈P.multiplier r b A α * P.price b α N K M⌉₊

theorem slotStream (P : Settings) (B : Bank V c) (r : ℕ) (G : SimpleGraph V)
    (b A : ℕ) (α : ℝ) (s t : V) :
    (P.slotWriter B r G b A α).run (P.fuel b α (Fintype.card V)) (P.start s t) =
      (printPath (P.askSlots B r G b A α) (P.heightCap (Fintype.card V)) s t).send
        (fun w => (true,w)) :=
  Stream.stream_eq (nodeSlots_leafBound B r b A α (P.serveSlots B r G b A) _) s t le_rfl

theorem slotStack (P : Settings) (B : Bank V c) (r : ℕ) (G : SimpleGraph V)
    (b A : ℕ) (α : ℝ) (s t : V) :
    let m := P.heightCap (Fintype.card V)
    let R := baseRadius b α
    Stream.Plan m R (P.start s t) ∧
      ∀ z, Stream.Plan m R z → z.length ≤ R+m+2 ∧
        ∀ v w i, (.inr (v,w),i) ∈ (P.slotWriter B r G b A α z).support → Stream.Plan m R w := by
  intro m R
  exact ⟨Stream.Plan.initial _ _ _ _,fun _ hz =>
    ⟨hz.length_le,fun _ _ _ hs => hz.advance (nodeSlots_leafBound _ _ _ _ _ _ _) hs⟩⟩

theorem slotBound (P : Settings) (B : Bank V c) (r : ℕ) (G : SimpleGraph V)
    (b A : ℕ) (α : ℝ) (s t : V) (K : ℕ) (M : ℝ) :
    Bound (P.slotLaw B r G b A α s t K M)
      ⌈P.multiplier r b A α * P.price b α (Fintype.card V) K M⌉₊ :=
  Scribe.limited_bound _ _ _ _

theorem Ready.coefficient_nonneg (h : P.Ready b A α) (N : ℕ) :
    0 ≤ P.coefficient b α N := by
  have := h.positive
  have := P.pos
  unfold coefficient factor rate
  positivity

theorem Ready.price_mass (h : P.Ready b A α) {W : ℝ} (hm : W ≤ M) (N d : ℕ) :
    P.price b α N d W ≤ P.price b α N d M := by
  rw [h.price_eq,h.price_eq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hm (by positivity))) (h.coefficient_nonneg _)

end Settings

theorem Promise.slotDeadline (hw : Promise p b A α) (h : P.Ready b A α)
    (hc : Capacity G c) (hB : CoversGraph B G) (r : ℕ)
    (hm : OnePin.mass (cut G s (weight c)) ≤ M)
    (hcap : P.cap b α G s c p.length) (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels)
    (hk : G.dist s t ≤ K) :
    let N := Fintype.card V
    Meets (P.slotLaw B r G b A α s t K M) (Forest.Printed G s t)
      (P.multiplier r b A α * P.price b α N p.length (OnePin.mass (cut G s (weight c))))
      ((P.heightCap N:ℝ)*(2*p.length*P.nodeRisk r b A α)) := by
  intro N
  have hg : P.γ ≤ 1 := h.small.trans
    (threshold_bounds hw.pos hw.small (hw.radius.trans hw.bound) b).2
  obtain ⟨f,hp⟩ := path_profiles p (p.isPath_of_length_eq_dist hw.shortest)
    (hw.resists h.small) P.pos hg (P.radius_one b α)
    (by linarith [h.positive] : 0 < P.θ/4) (by linarith [h.upper])
  have hh : 0 < fraction P.γ := by have := P.pos; unfold fraction; positivity
  have hu := P.mult_nonneg r b A α
  have hlev (S : Finset (Span p.length)) (hs : Separate S) :
      ∑ I ∈ S, P.multiplier r b A α * (P.factor*P.fee b α c f I) ≤
        P.multiplier r b A α * P.levelsPrice b α N p.length (OnePin.mass (cut G s (weight c))) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.level hp le_rfl S hs) hu
  have hprint := (hw.reliableSlots h hc hB r hp hcap hL).print hh hw.length.1 hw.length.2 hlev
  have ht := (mul_le_mul_of_nonneg_left ((h.price_mass hm N p.length).trans
    (P.price_mono b α N (hw.shortest.trans_le hk) M)) hu).trans (Nat.le_ceil _)
  unfold Settings.slotLaw
  apply limit_print _ ht
  rw [Settings.slotStream,Settings.price,mul_left_comm]
  exact hprint.send (fun _ q => ⟨rfl,q⟩)

end PathPrinting.Balls
