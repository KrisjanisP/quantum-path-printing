module

public import PathPrinting.FrameBanks

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten

namespace Spool
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {c : V → ℕ}
  {R : Rules} {g n K : ℕ} {M W α : ℝ} {s t : V} {r : Writer R g n G c I}

def Fits (V I : Type) [Fintype V] [Fintype I] (R : Rules) (g n K : ℕ) (M : ℝ) :=
  Fintype.card (Banks V I (2*(driver R g n).depth) (timer R g n K M)) ≤ 2^outerBits R n

def Delivers (r : Writer R g n G c I) (K : ℕ) (M : ℝ) (s t : V) (W α : ℝ) :=
  Observer.Covered (history r K M) (ceiling n K M) ∧
    Meets (history r K M) (fun z => Forest.Printed G s t z.1)
      (successPrice n (G.dist s t) W) ((n:ℝ)^(-α))

theorem delivers (hn : Fintype.card V = n) (hr : (driver R g n).Reports r n K M s t W α) :
    Delivers r K M s t W α := by
  rw [Delivers,history_eq hn]
  exact hr

end Spool

/-- Accuracy and access promises are used only for the joint event.
The cap needs no promise. At K ≤ n, M ≤ 2n² and at most 2^N slot
indices the between-tick banks have an explicit quadratic width in N.
No bound on memory used inside a single timed recipe is asserted. -/
def FrameRuns (R : Rules) (g n : ℕ) (β α : ℝ) :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℕ) (s t : V) (slots : List I) (read : Fetch V I), Fintype.card V = n →
    ∃ r : Spool.Writer R g n G c I, Spool.Executes R g n G c slots s t read r ∧
      ∀ K M, Observer.Covered (Spool.history r K M) (ceiling n K M) ∧
        (Fintype.card I ≤ 2^size n → K ≤ n → M ≤ 2*(n:ℝ)^2 → Spool.Fits V I R g n K M) ∧
        ∀ p : G.Walk s t, p.IsPath → DeletionCount p β → Capacity G c →
          let W := OnePin.mass (cut G s (weight c))
          W ≤ M → M ≤ 2*(n:ℝ)^2 → G.dist s t ≤ K → Represents G read → (∀ i, i ∈ slots) →
          p.length = G.dist s t ∧ Spool.Delivers r K M s t W α

theorem Ten.Public.frames {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) :
    FrameRuns R g n β α := by
  intro V I _ _ _ G c s t slots read hn
  obtain ⟨r,hr⟩ := Spool.compile G c slots s t read h
  refine ⟨r,hr,?_⟩
  intro K M
  obtain ⟨hb,hs⟩ := h.runs 0 0 1 G c s t slots read K M hn
  refine ⟨?_,fun hi hk hm => h.banks hn hi hk hm,?_⟩
  · rw [Spool.history_eq hn]
    apply hr.implements.covered
    rw [hr.implements.law]
    exact hb.stretch _
  intro p hp hd hc W hw hm hk ha hi
  obtain ⟨he,hz⟩ := hs p hp hd hc hw hm hk ha hi
  exact ⟨he,Spool.delivers hn (hr.implements.reports hz)⟩

theorem electrical_frames {β α : ℝ} (hb : 0 < β) (hu : β ≤ 1) (ha : 0 ≤ α) :
    ∃ (R : Rules) (g n₀ : ℕ), ∀ n ≥ n₀, Public R g n β α ∧ FrameRuns R g n β α := by
  obtain ⟨R,g,n₀,h₀⟩ := eventually_public hb hu ha
  exact ⟨R,g,n₀,fun n hn => ⟨h₀ n hn,(h₀ n hn).frames⟩⟩

end PathPrinting.Electrical
