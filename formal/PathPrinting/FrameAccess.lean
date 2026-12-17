module

public import PathPrinting.FramePower
public import PathPrinting.PayModels

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Ten Forest Physical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V} {s t : V}
  {R : Rules} {g n D : ℕ} {β α : ℝ} {a : Fetch V I} {slots : List I}

/-- No distance input. The public cap uses the order, while the
joint shortest-output bound uses the source zone and true distance. -/
def Spool.Access (R : Rules) (g n D : ℕ) (β α : ℝ) (G : SimpleGraph V) (s t : V)
    (slots : List I) (a : Fetch V I) :=
  let M := 2*(D:ℝ)*n
  let W := 2*(D:ℝ)*(zone G s).card
  ∃ r : Spool.Writer R g n G (fun _ => 2*D) I,
    Spool.Executes R g n G (fun _ => 2*D) slots s t a r ∧
    Spool.Fits V I R g n n M ∧ Observer.Covered (Spool.history r n M) (ceiling n n M) ∧
    ∀ p : G.Walk s t, p.IsPath → DeletionCount p β →
      p.length = G.dist s t ∧ Spool.Delivers r n M s t W α

theorem Ten.Public.frame_access (h : Public R g n β α) (hn : Fintype.card V = n)
    (hi : Fintype.card I ≤ 2^size n) (hD : 0 < D) (hDn : D ≤ n)
    (hc : ∀ v, ports G v ≤ D) (ha : Represents G a) (hs : ∀ i, i ∈ slots) (s t : V) :
    Spool.Access R g n D β α G s t slots a := by
  obtain ⟨r,hr,hall⟩ := h.frames G (fun _ => 2*D) s t slots a hn
  let M := 2*(D:ℝ)*n
  have hm : M ≤ 2*(n:ℝ)^2 := by unfold M; rw [sq,← mul_assoc]; gcongr
  refine ⟨r,hr,(hall n M).2.1 hi le_rfl hm,(hall n M).1,?_⟩
  intro p hp hd
  obtain ⟨he,hz⟩ := h.uniform_component hn hp hd hD hDn hc ha hs 0 0 1
  rw [uniform_mass_eq] at hz
  exact ⟨he,Spool.delivers hn (hr.implements.reports hz)⟩

private theorem padded_slots (hn : 0 < n) (hd : D ≤ n) :
    Fintype.card (Fin (2^Nat.clog 2 D)) ≤ 2^size n := by
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.clog_mono_right 2 (show D ≤ 2*n by omega)).trans (logs hn).2.1)

theorem frames_list (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (L : Lists G (Nat.clog 2 D)) (s t : V) :
    Spool.Access R g n D β α G s t (List.finRange _) L.neighbor :=
  h.frame_access hn (padded_slots h.order hDn) hD hDn hc
    (listFetch_represents L) List.mem_finRange s t

theorem frames_slots (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (Nat.clog 2 D)) (s t : V) :
    Spool.Access R g n D β α G s t (List.finRange _) (slotFetch P) :=
  h.frame_access hn (padded_slots h.order hDn) hD hDn hc
    (slotFetch_represents P) List.mem_finRange s t

theorem frames_matrix (h : Public R g n β α) (hn : Fintype.card V = n)
    (test : V → V → Bool) (ht : ∀ u v, G.Adj u v ↔ test u v = true) (s t : V) :
    Spool.Access R g n n β α G s t Finset.univ.toList (matrixFetch test) := by
  have hu := padded_slots h.order (D := n) le_rfl
  rw [Fintype.card_fin] at hu
  have hi := hn.le.trans ((Nat.le_pow_clog (by decide : 1 < 2) n).trans hu)
  exact h.frame_access hn hi h.order le_rfl (fun v => (ports_le G v).trans hn.le)
    (matrixFetch_represents test ht) (by simp) s t

end PathPrinting.Electrical
