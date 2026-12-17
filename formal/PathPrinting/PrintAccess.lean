module

public import PathPrinting.InstallRoot
public import PathPrinting.MatrixPorts

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Balls Slots Paid Ten Forest Physical

variable {V I : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {R : Rules} {g n D : ℕ} {β α : ℝ} {read : Fetch V I} {slots : List I}

omit [Fintype V] in
theorem listFetch_represents {b : ℕ} (L : Lists G b) : Represents G L.neighbor := by
  intro u v
  exact ⟨fun h => ⟨_,(L.spec _ _ _).mpr ⟨h,rfl⟩⟩,fun ⟨i,hi⟩ => ((L.spec u i v).mp hi).1⟩

theorem uniform_mass_eq (G : SimpleGraph V) (s : V) (D : ℕ) :
    OnePin.mass (cut G s (weight (fun _ => 2*D))) = 2*(D:ℝ)*(zone G s).card := by
  unfold weight
  rw [terminal_mass,Finset.sum_const,smul_eq_mul,mul_comm]
  push_cast
  ring

theorem uniform_mass (G : SimpleGraph V) (s : V) (D : ℕ) :
    OnePin.mass (cut G s (weight (fun _ => 2*D))) ≤ 2*(D:ℝ)*Fintype.card V := by
  rw [uniform_mass_eq]
  exact_mod_cast Nat.mul_le_mul_left (2*D) (Finset.card_le_univ (zone G s))

/-- The public cap uses all vertices, while success is priced at the actual
initial component mass. -/
theorem Ten.Public.uniform_component [DecidableEq V] (h : Public R g n β α)
    (hn : Fintype.card V = n) (hp : p.IsPath) (hd : DeletionCount p β)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (hr : Represents G read) (hi : ∀ i, i ∈ slots) (draw run fee : ℕ) :
    let M := 2*(D:ℝ)*n
    p.length = G.dist s t ∧ Service (install R g n draw run fee) G (fun _ => 2*D) s t
      slots read n M (quote n draw run fee n M)
      (quote n draw run fee (G.dist s t) (OnePin.mass (cut G s (weight (fun _ => 2*D)))))
      ((n:ℝ)^(-α)) := by
  intro M
  have hCap : Capacity G (fun _ => 2*D) :=
    ⟨fun _ => by omega,fun v => (hc v).trans (by omega)⟩
  have hw : OnePin.mass (cut G s (weight (fun _ => 2*D))) ≤ M := by
    simpa [hn,M] using uniform_mass G s D
  have hm : M ≤ 2*(n:ℝ)^2 := by
    unfold M
    rw [sq,← mul_assoc]
    gcongr
  have hS := h.sound hn hp hd hCap hw hm draw run fee
  have hwit := witness_of_count p hp h.positive hd (root_density h.positive h.unit).2.2
  have hk : G.dist s t ≤ n := hwit.1.symm.le.trans (hS.length hwit)
  exact (h.runs draw run fee G _ s t slots read n M hn).2
    p hp hd hCap hw hm hk hr hi

/-- K = n is sufficient without a supplied distance. There is one
public capacity for the whole run, including every deletion filter. -/
theorem Ten.Public.uniform [DecidableEq V] (h : Public R g n β α)
    (hn : Fintype.card V = n) (hp : p.IsPath) (hd : DeletionCount p β)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (hr : Represents G read) (hi : ∀ i, i ∈ slots) (draw run fee : ℕ) :
    let M := 2*(D:ℝ)*n
    p.length = G.dist s t ∧ Service (install R g n draw run fee) G (fun _ => 2*D) s t
      slots read n M (quote n draw run fee n M) (quote n draw run fee (G.dist s t) M)
      ((n:ℝ)^(-α)) := by
  intro M
  have hw : OnePin.mass (cut G s (weight (fun _ => 2*D))) ≤ M := by
    simpa [hn,M] using uniform_mass G s D
  obtain ⟨he,hb,hgood⟩ := h.uniform_component hn hp hd hD hDn hc hr hi draw run fee
  refine ⟨he,hb,hgood.weaken (fun _ hz => hz) ?_ le_rfl⟩
  unfold quote tariff
  gcongr

end PathPrinting.Electrical
