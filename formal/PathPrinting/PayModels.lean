module

public import PathPrinting.PayPower
public import PathPrinting.PrintModels

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Ten Forest Physical Scheme

variable {V S : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {R : Rules} {g n D : ℕ} {β α : ℝ}

/-- The cap uses K=n and M=2Dn; success uses the actual distance and
the mass 2D times the size of the starting component. -/
theorem timed_list (h : Public R g n β α) (hn : Fintype.card V = n)
    (hp : p.IsPath) (hd : DeletionCount p β) (hD : 0 < D) (hDn : D ≤ n)
    (hc : ∀ v, ports G v ≤ D) (L : Lists G (Nat.clog 2 D))
    {r : TimedState G (fun _ => 2*D) S}
    (hr : (driver R g n).Implements G _ s t (List.finRange _) L.neighbor n r) :
    let M := 2*(D:ℝ)*n
    p.length = G.dist s t ∧ (driver R g n).Reports r n n M s t
      (2*(D:ℝ)*(zone G s).card) α := by
  obtain ⟨he,hs⟩ := h.uniform_component hn hp hd hD hDn hc
    (listFetch_represents L) List.mem_finRange 0 0 1
  rw [uniform_mass_eq] at hs
  exact ⟨he,hr.reports hs⟩

/-- Slot access has the same public cap and component-sensitive success cost. -/
theorem timed_slots (h : Public R g n β α) (hn : Fintype.card V = n)
    (hp : p.IsPath) (hd : DeletionCount p β) (hD : 0 < D) (hDn : D ≤ n)
    (hc : ∀ v, ports G v ≤ D) (P : Ports G (Nat.clog 2 D))
    {r : TimedState G (fun _ => 2*D) S}
    (hr : (driver R g n).Implements G _ s t (List.finRange _) (slotFetch P) n r) :
    let M := 2*(D:ℝ)*n
    p.length = G.dist s t ∧ (driver R g n).Reports r n n M s t
      (2*(D:ℝ)*(zone G s).card) α := by
  obtain ⟨he,hs⟩ := h.uniform_component hn hp hd hD hDn hc
    (slotFetch_represents P) List.mem_finRange 0 0 1
  rw [uniform_mass_eq] at hs
  exact ⟨he,hr.reports hs⟩

/-- Matrix access caps mass at 2n² but charges success for the initial
component, with mass 2n times its size. -/
theorem timed_matrix (h : Public R g n β α) (hn : Fintype.card V = n)
    (hp : p.IsPath) (hd : DeletionCount p β) (test : V → V → Bool)
    (ht : ∀ u v, G.Adj u v ↔ test u v = true)
    {r : TimedState G (fun _ => 2*n) S}
    (hr : (driver R g n).Implements G _ s t Finset.univ.toList (matrixFetch test) n r) :
    let M := 2*(n:ℝ)^2
    p.length = G.dist s t ∧ (driver R g n).Reports r n n M s t
      (2*(n:ℝ)*(zone G s).card) α := by
  obtain ⟨he,hs⟩ := h.uniform_component (slots := Finset.univ.toList) hn hp hd h.order le_rfl
    (fun v => (ports_le G v).trans hn.le) (matrixFetch_represents test ht) (by simp) 0 0 1
  rw [uniform_mass_eq] at hs
  have hM : 2*(n:ℝ)*n = 2*(n:ℝ)^2 := by ring
  rw [hM] at hs
  exact ⟨he,hr.reports hs⟩

end PathPrinting.Electrical
