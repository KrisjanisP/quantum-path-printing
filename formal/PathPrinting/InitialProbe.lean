module

public import PathPrinting.Search
public import PathPrinting.Probe
public import PathPrinting.Volumes

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Slots Schedule
open scoped PathPrinting.GraphFlow

variable {V : Type} [Fintype V]

def terminalLayout (G : SimpleGraph V) (x y : V) (c : V → ℕ) (h : ℕ) :=
  Layout.layout (Search.net G) (fun u : Bool => if u then x else y) c h

theorem terminal_valid {G H : SimpleGraph V} (hHG : H ≤ G) (x y : V)
    (hne : x ≠ y) (c : V → ℕ) (hc : ∀ v, 1 ≤ c v)
    (hp : ∀ v, ports G v ≤ c v) (h : ℕ) (hh : 1 ≤ h) :
    (terminalLayout H x y c h).Valid (fun z => (c z : ℝ)) h := by
  have hinj : Function.Injective (fun u : Bool => if u then x else y) := by
    intro a b
    cases a <;> cases b <;> simp [hne, hne.symm]
  exact Layout.layout_valid _ _ _ _
    (fun v => (inc_le_ports hHG _ (Search.net_ok H) v).trans (hp v))
    (Layout.pinCount_le_of_injective _ _ _ hinj hc hh)

theorem terminal_mass (G : SimpleGraph V) (x : V) (c : V → ℕ) :
    OnePin.mass (cut G x (fun z => (c z : ℝ))) =
      (↑(∑ z ∈ zone G x, c z : ℕ) : ℝ) := by
  classical
  let Q : Search G := ⟨x, c, 0, 0, fun _ => false⟩
  exact Q.volume_zone (SimpleGraph.Reachable.refl x)

theorem terminal_mass_ge (G : SimpleGraph V) (x : V) (c : V → ℕ)
    (hc : ∀ v, 1 ≤ c v) :
    1 ≤ OnePin.mass (cut G x (fun z => (c z : ℝ))) := by
  classical
  have hl : (1 : ℝ) ≤ cut G x (fun z => (c z : ℝ)) x := by
    simpa [cut] using (show (1 : ℝ) ≤ c x by exact_mod_cast hc x)
  exact hl.trans (Finset.single_le_sum (fun v _ => cut_nonneg G x _
    (fun v => Nat.cast_nonneg (c v)) v) (Finset.mem_univ _))

end PathPrinting.Forest
