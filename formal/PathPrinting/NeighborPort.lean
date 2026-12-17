module

public import PathPrinting.GroverSearch
public import PathPrinting.NeighborList
public import PathPrinting.MatrixPorts

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph Paid

variable {V : Type} {c : V → ℕ} {G : SimpleGraph V}

abbrev Bank (V : Type) (c : V → ℕ) := (v : V) → Fin (c v) → Option V

def CoversGraph (B : Bank V c) (G : SimpleGraph V) :=
  ∀ v u, G.Adj v u ↔ ∃ i, B v i = some u

theorem lists_covers (L : Physical.Lists G p) :
    CoversGraph L.neighbor G := by
  intro v u
  constructor
  · intro h
    exact ⟨L.atPort v u, (L.spec _ _ _).mpr ⟨h, rfl⟩⟩
  · rintro ⟨i, hi⟩
    exact ((L.spec _ _ _).mp hi).1

def locate (B : Bank V c) (r : ℕ) (v : V) (f : V → Bool) : Paid (Option V) :=
  (Grover.search (fun i => (B v i).any f) r).send (fun q => q.bind (B v))

def Located (G : SimpleGraph V) (v : V) (f : V → Bool) : Option V → Prop
  | none => ∀ u, G.Adj v u → f u ≠ true
  | some u => G.Adj v u ∧ f u = true

def fresh [DecidableEq V] (B : Bank V c) (r : ℕ) : Fresh V :=
  fun v S => locate B r v (fun u => decide (u ∉ S))

theorem CoversGraph.locate_spec {B : Bank V c} (h : CoversGraph B G)
    (r : ℕ) (v : V) (f : V → Bool) :
    Meets (locate B r v f) (Located G v f)
      (10*r*Real.sqrt (c v)) ((3/4:ℝ)^r) := by
  apply (Grover.search_spec (fun i => (B v i).any f) r).send
  intro q hq
  cases q with
  | none =>
    intro u hu hf
    obtain ⟨i, hi⟩ := (h v u).mp hu
    exact hq ⟨i, by simp [hi, hf]⟩
  | some i =>
    cases hi : B v i with
    | none => simp [Grover.Answer, hi] at hq
    | some u =>
      have hf : f u = true := by simpa [Grover.Answer, hi] using hq
      simpa [hi, Located] using And.intro ((h v u).mpr ⟨i, hi⟩) hf

theorem CoversGraph.fresh_spec [DecidableEq V] {B : Bank V c} (h : CoversGraph B G)
    (r : ℕ) (v : V) (S : Finset V) :
    Meets (fresh B r v S) (Found G v S)
      (10*r*Real.sqrt (c v)) ((3/4:ℝ)^r) := by
  apply (h.locate_spec r v (fun u => decide (u ∉ S))).weaken
  · intro q hq
    cases q with
    | none =>
      intro u hu
      by_contra hn
      exact hq u hu (decide_eq_true hn)
    | some u =>
      exact ⟨hq.1, of_decide_eq_true hq.2⟩
  · exact le_rfl
  · exact le_rfl

theorem CoversGraph.locate_sound {B : Bank V c} (h : CoversGraph B G)
    (r : ℕ) (v : V) (f : V → Bool) {u : V} {k : ℕ}
    (hu : (some u,k) ∈ (locate B r v f).support) :
    G.Adj v u ∧ f u = true := by
  obtain ⟨⟨q, cost⟩, hq, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  have heq : q.bind (B v) = some u := congrArg Prod.fst he
  have hcost : cost = k := congrArg Prod.snd he
  subst cost
  cases q with
  | none => simp at heq
  | some i =>
    have hi : B v i = some u := by simpa using heq
    have hm := Grover.search_sound (fun i => (B v i).any f) r hq
    exact ⟨(h v u).mpr ⟨i, hi⟩, by simpa [hi] using hm⟩

theorem locate_bound (B : Bank V c) (r : ℕ) (v : V) (f : V → Bool) :
    Bound (locate B r v f) (r*(2*Grover.window (c v)+2)) :=
  (Grover.search_bound (fun i => (B v i).any f) r).send _

end PathPrinting.Balls
