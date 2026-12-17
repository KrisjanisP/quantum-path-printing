module

public import PathPrinting.StreamLedger
public import PathPrinting.ScribeBranch

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type} {P : Pricing}

/-- Free continuing transitions consume credit. Paid transitions may
replenish it at a rate of two units per power. A terminal step is extra. -/
def Amortized (step : Scribe V S) (φ : S → ℕ) : Prop :=
  ∀ x v y w, (.inr (v,y),w) ∈ (step x).support → 1 + φ y ≤ φ x + 2*w

theorem Ledger.ticks {t : Timed P V S} {step : Scribe V S} {φ : S → ℕ}
    (hm : ∀ x m, (t x m).law = (step x).timeout m) (hp : Amortized step φ)
    {k m : ℕ} {x : S} {z : Page V} {ls : List (List ℕ)} (h : Ledger t k x m z ls) :
    ls.length ≤ 2*z.2 + φ x + 1 := by
  induction h with
  | empty => simp
  | abortStep => simp
  | stop => simp
  | @more k m w x y l ls v z hs _ _ ih =>
    rw [hm,Paid.timeout] at hs
    obtain ⟨⟨a,b⟩,ha,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    dsimp only at he
    split at he
    · simp only [Prod.mk.injEq,Option.some.injEq] at he
      rcases he with ⟨rfl,rfl⟩
      have := hp _ _ _ _ ha
      simp only [List.length_cons]
      omega
    · simp at he

variable {I : Type} {R : I → Type}

def phaseCredit (φ : ∀ i, R i → ℕ) (u : ℕ) : Phases R → ℕ
  | none => u+1
  | some ⟨i,x⟩ => φ i x

theorem branch_credit (first : Paid I) (program : ∀ i, Scribe V (R i)) (start : ∀ i, R i)
    (φ : ∀ i, R i → ℕ) (u : ℕ) (h : ∀ i, Amortized (program i) (φ i))
    (hs : ∀ i, φ i (start i) ≤ u) :
    Amortized (branch first program start) (phaseCredit φ u) := by
  rintro (_|⟨i,x⟩) v y w hy
  · rw [branch,Paid.send] at hy
    obtain ⟨⟨j,b⟩,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    simp only [Prod.mk.injEq,Sum.inr.injEq] at he
    rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
    simp only [phaseCredit]
    have := hs j
    omega
  · rw [branch,Paid.send] at hy
    obtain ⟨⟨_ | ⟨a,z⟩,b⟩,hz,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    · simp [liftTick] at he
    · simp only [liftTick,Prod.mk.injEq,Sum.inr.injEq] at he
      rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
      exact h i x a z b hz

end PathPrinting.Scribe
