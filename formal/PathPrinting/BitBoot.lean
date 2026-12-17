module

public import PathPrinting.BitLog
public import PathPrinting.BitSchedule

@[expose] public section
namespace PathPrinting.Bits

variable {b k : ℕ}

private def setInput (s : ClockIn b) : Line 7 (width b) :=
  fun i => ⟨.const (encode 7 [clock b] s i), .const false, .const false,
    fun a _ _ => a⟩

/-- In a fixed addressed entry the clock is known. Loading it is
itself a list of bit writes, independent of the previous data. -/
theorem boot (s : ClockIn b) :
    ∃ l : Code 7 (width b), l.length = 7*width b ∧
      ∀ m, Loaded s false (l.run m) := by
  obtain ⟨l,hl,he⟩ := (setInput s).serial true
  refine ⟨l,hl,?_⟩
  intro m
  have h : l.run m false = encode 7 [clock b] s := he m
  unfold Loaded
  rw [h]
  exact wordAt_encode (j := 0) (by decide) (by simp) s

structure Driver (b k : ℕ) where
  load : Code 7 (width b)
  phases : Chain b k

def Driver.Valid (d : Driver b k) (s : ClockIn b) :=
  d.load.length = 7*width b ∧ (∀ m, Loaded s false (d.load.run m)) ∧ d.phases.Valid false

def Driver.cost (d : Driver b k) := d.load.length + d.phases.cost

theorem Driver.Valid.cost_le {d : Driver b k} {s : ClockIn b} (h : d.Valid s) :
    d.cost ≤ price b k :=
  Nat.add_le_add h.1.le h.2.2.cost_le

theorem drivers (b k : ℕ) :
    ∃ p : Chain b k, ∀ s : ClockIn b, ∃ d : Driver b k, d.phases = p ∧ d.Valid s := by
  obtain ⟨p,hp⟩ := chain_exists b k false
  refine ⟨p,?_⟩
  intro s
  obtain ⟨l,hl,he⟩ := boot s
  exact ⟨⟨l,p⟩,rfl,hl,he,hp⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def Driver.evolve (d : Driver b k) (U : H →L[ℝ] H) (m : Memory b) :=
  d.phases.evolve U (d.load.run m)

theorem Driver.Valid.evolve_eq {d : Driver b k} {s : ClockIn b} (h : d.Valid s)
    (U : H →L[ℝ] H) (m : Memory b) :
    d.evolve U m = Comparison.circuit b (1-1/(s.val:ℝ)) U k :=
  h.2.2.evolve_eq s _ (h.2.1 m) U

end PathPrinting.Bits
