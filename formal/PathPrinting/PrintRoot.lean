module

public import PathPrinting.BudgetGuard
public import PathPrinting.PrintBudget
public import PathPrinting.LightRoot
public import PathPrinting.RiskCharge

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Balls Slots Paid

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {c : V → ℕ} {β a M δ ε : ℝ} {C : Scheme}
  {read : Fetch V I} {slots : List I} {K : ℕ}

/-- Use the simple public tariff for the installed scheme. The other
branch keeps the abstract result valid for schemes with larger costs. -/
def deadline (C : Scheme) (a : ℝ) (n K : ℕ) (M : ℝ) :=
  ⌈max (1+C.price a n K M) (1+C.N^800*C.weightFee*Real.sqrt (K*M))⌉₊

/-- K and M are upper bounds. The printer has no argument for a
witness, the true shortest length, or the actual component volume. -/
def program (C : Scheme) (a : ℝ) (G : SimpleGraph V) (c : V → ℕ) (s t : V)
    (slots : List I) (read : Fetch V I) (K : ℕ) (M : ℝ) :=
  let r := C.printer G c slots
  let step := beginAt (vertices (r.writer G read)) s (r.start G s t)
  step.limited (r.fuel+1) none (C.deadline a (Fintype.card V) K M)

theorem program_bound (C : Scheme) (a : ℝ) (G : SimpleGraph V) (c : V → ℕ) (s t : V)
    (slots : List I) (read : Fetch V I) (K : ℕ) (M : ℝ) :
    Bound (C.program a G c s t slots read K M) (C.deadline a (Fintype.card V) K M) :=
  Scribe.limited_bound _ _ _ _

def Delivers (C : Scheme) (a : ℝ) (G : SimpleGraph V) (c : V → ℕ) (s t : V)
    (slots : List I) (read : Fetch V I) (K : ℕ) (M ε : ℝ) :=
  Bound (C.program a G c s t slots read K M) (C.deadline a (Fintype.card V) K M) ∧
  Meets (C.program a G c s t slots read K M) (Forest.Printed G s t)
    (1+C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c)))) ε

/-- The success event prices the actual component volume and distance.
Every history, even an unsuccessful one, observes the public deadline. -/
theorem Sound.root_of {ρ : ℝ} (h : C.Sound p c β (rootDensity β) a M δ)
    (hb : β ≤ 1) (hk : G.dist s t ≤ K) (hρ : 0 ≤ ρ) (he : ρ ≤ ε)
    (ho : TrueCall G s t p (rootDensity β) →
      let r := C.printer G c slots
      Meets ((r.writer G read).run r.fuel (r.start G s t)) (Delivered G read s t p.length)
        (C.price a (Fintype.card V) (G.dist s t) (OnePin.mass (cut G s (weight c)))) ρ) :
    p.length = G.dist s t ∧ C.Delivers a G c s t slots read K M ε := by
  have hw := witness_of_count p h.path h.positive h.count (root_density h.positive hb).2.2
  have hc : TrueCall G s t p (rootDensity β) :=
    ⟨le_rfl,hw,p.mapLe le_rfl,by simpa using hw.1,.nil,.nil,by simp⟩
  have hp := ho hc
  dsimp only at hp
  rw [hw.1] at hp
  have hm : 0 ≤ OnePin.mass (cut G s (weight c)) :=
    Finset.sum_nonneg fun v _ => cut_nonneg G s _ (weight_nonneg _) v
  have hcost := h.price_mono hk hm h.mass
  have ht := beginAt_print hρ hp
  refine ⟨hw.1,C.program_bound a G c s t slots read K M,?_⟩
  exact limit_print (ht.weaken (fun _ hz => hz) le_rfl he)
    ((add_le_add_right hcost 1).trans ((le_max_left _ _).trans (Nat.le_ceil _)))

theorem Sound.root (h : C.Sound p c β (rootDensity β) a M δ)
    (hb : β ≤ 1) (hk : G.dist s t ≤ K) (hr : Represents G read) (hi : ∀ i, i ∈ slots)
    (he : C.A.treeRisk δ (2*C.depth) ≤ ε) :
    p.length = G.dist s t ∧ C.Delivers a G c s t slots read K M ε :=
  h.root_of hb hk (C.A.treeRisk_pos h.risk _).le he (fun hc => h.prints hc hr hi)

end PathPrinting.Electrical.Scheme
