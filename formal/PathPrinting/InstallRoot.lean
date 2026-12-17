module

public import PathPrinting.InstallReady
public import PathPrinting.RiskRoot

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten

/-- Polynomial in the dyadic logarithmic size, linear in the three
external tariffs. These tariffs are not derived gate costs. -/
def tariff (n draw run fee : ℕ) :=
  (size n:ℝ)^800 * (1+(draw:ℝ)+run+fee)

def quote (n draw run fee d : ℕ) (W : ℝ) :=
  1 + tariff n draw run fee * Real.sqrt (d*W)

namespace Ten.Public
variable {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α)
include h

theorem coefficient (draw run fee : ℕ) :
    (install R g n draw run fee).coefficient (1/256) n ≤ tariff n draw run fee :=
  (h.funding draw run fee).2

theorem price (draw run fee d : ℕ) (W : ℝ) :
    1+(install R g n draw run fee).price (1/256) n d W ≤ quote n draw run fee d W :=
  add_le_add_right (mul_le_mul_of_nonneg_right (h.coefficient draw run fee)
    (Real.sqrt_nonneg _)) _

theorem deadline_eq (draw run fee K : ℕ) (M : ℝ) :
    (install R g n draw run fee).deadline (1/256) n K M = ⌈quote n draw run fee K M⌉₊ :=
  congrArg (fun x : ℝ => ⌈x⌉₊) (max_eq_right (h.price draw run fee K M))

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V} {M : ℝ}
  {p : G.Walk s t} {c : V → ℕ} {read : Fetch V I} {slots : List I} {K : ℕ}

theorem delivers (hn : Fintype.card V = n) (hp : p.IsPath) (hd : DeletionCount p β)
    (hc : Capacity G c) (hw : OnePin.mass (cut G s (weight c)) ≤ M) (hm : M ≤ 2*(n:ℝ)^2)
    (hk : G.dist s t ≤ K) (hr : Represents G read) (hi : ∀ i, i ∈ slots) (draw run fee : ℕ) :
    p.length = G.dist s t ∧ (install R g n draw run fee).Delivers (1/256) G c s t
      slots read K M ((n:ℝ)^(-α)) := by
  apply (h.sound hn hp hd hc hw hm draw run fee).root_weighted h.unit hk hr hi
  intro hdist
  rw [hn]
  exact h.risk draw run fee hdist (hw.trans hm)

end Ten.Public

/-- Joint hard and high-confidence bounds in the paid measurement
model. The observation includes all writes made before an abort. -/
def Service {V I : Type} [Fintype V] [DecidableEq V] (C : Scheme)
    (G : SimpleGraph V) (c : V → ℕ) (s t : V) (slots : List I) (read : Fetch V I)
    (K : ℕ) (M cap T ε : ℝ) :=
  let law := C.program (1/256) G c s t slots read K M
  Bound law ⌈cap⌉₊ ∧ Meets law (Forest.Printed G s t) T ε

def Runs (R : Rules) (g n : ℕ) (β α : ℝ) :=
  ∀ (draw run fee : ℕ) {V I : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V → ℕ) (s t : V) (slots : List I) (read : Fetch V I)
    (K : ℕ) (M : ℝ), Fintype.card V = n →
    let C := install R g n draw run fee
    let W := OnePin.mass (cut G s (weight c))
    Bound (C.program (1/256) G c s t slots read K M) ⌈quote n draw run fee K M⌉₊ ∧
    ∀ p : G.Walk s t, p.IsPath → DeletionCount p β → Capacity G c →
      W ≤ M → M ≤ 2*(n:ℝ)^2 → G.dist s t ≤ K → Represents G read → (∀ i, i ∈ slots) →
      p.length = G.dist s t ∧ Service C G c s t slots read K M
        (quote n draw run fee K M) (quote n draw run fee (G.dist s t) W) ((n:ℝ)^(-α))

theorem Ten.Public.runs {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) :
    Runs R g n β α := by
  intro draw run fee V I _ _ G c s t slots read K M hcard C W
  have hcap := C.program_bound (1/256) G c s t slots read K M
  rw [hcard,show C.deadline (1/256) n K M = _ from h.deadline_eq draw run fee K M] at hcap
  refine ⟨hcap,?_⟩
  intro p hp hd hc hw hm hk hr hi
  obtain ⟨hdist,_,hs⟩ := h.delivers hcard hp hd hc hw hm hk hr hi draw run fee
  refine ⟨hdist,hcap,hs.weaken (fun _ hz => hz) ?_ le_rfl⟩
  rw [hcard]
  exact h.price draw run fee _ _

/-- Choose public constants before n, tariffs, graph, terminals or
observations. Success includes producing an ordered shortest path and
paying the smaller price for actual distance and component volume. -/
theorem electrical_power {β α : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, Public R g n β α ∧ Runs R g n β α := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).runs⟩⟩

end PathPrinting.Electrical
