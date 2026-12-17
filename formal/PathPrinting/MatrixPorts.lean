module

public import PathPrinting.PortAssignment

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

variable {V : Type} {G : SimpleGraph V} {p : ℕ}

/-- Matrix access decodes a vertex label and tests its adjacency once. -/
def matrix (G : SimpleGraph V) (label : V ↪ Fin (2^p)) : Ports G p := by
  classical
  refine ⟨fun _ y => label y, fun x i => do
    let y ← Function.extend label some (fun _ => none) i
    if G.Adj x y then some (y, label x) else none, ?_⟩
  intro x i y j
  by_cases h : ∃ z, label z = i
  · obtain ⟨z, rfl⟩ := h
    simp only [label.injective.extend_apply]
    by_cases hz : G.Adj x z
    · simp [hz, label.injective.eq_iff, eq_comm]
      intro he _
      subst y
      exact hz
    · simp [hz, label.injective.eq_iff]
      intro ha he
      subst y
      exact (hz ha).elim
  · rw [Function.extend_apply' _ _ _ h]
    change none = some (y,j) ↔ _
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ hi
    exact (h ⟨y, hi.symm⟩).elim

/-- A padded list representation with one forward lookup per port. -/
structure Lists (G : SimpleGraph V) (p : ℕ) where
  atPort : V → V → Fin (2^p)
  neighbor : V → Fin (2^p) → Option V
  spec : ∀ x i y, neighbor x i = some y ↔ G.Adj x y ∧ i = atPort x y

/-- The first port in the finite range that points to the target. -/
def Lists.scan (L : Lists G p) (x y : V) : Option (Fin (2^p)) := by
  classical
  exact (List.finRange (2^p)).find? (fun i => L.neighbor x i = some y)

theorem Lists.scan_length (_L : Lists G p) :
    (List.finRange (2^p)).length = 2^p := List.length_finRange

theorem Lists.scan_spec (L : Lists G p) (x y : V) (i : Fin (2^p)) :
    L.scan x y = some i ↔ G.Adj x y ∧ i = L.atPort x y := by
  classical
  constructor
  · intro h
    unfold scan at h
    have hh := List.find?_some (p := fun k => decide (L.neighbor x k = some y)) h
    exact (L.spec x i y).mp (of_decide_eq_true hh)
  · rintro ⟨ha, rfl⟩
    have hn : L.neighbor x (L.atPort x y) = some y :=
      (L.spec _ _ _).mpr ⟨ha, rfl⟩
    have hs : (L.scan x y).isSome = true := by
      apply List.find?_isSome.mpr
      exact ⟨_, List.mem_finRange _, by simpa using hn⟩
    cases h : L.scan x y with
    | none => simp [h] at hs
    | some j =>
      have h' := h
      unfold scan at h'
      have hh := List.find?_some (p := fun k => decide (L.neighbor x k = some y)) h'
      have hj := (L.spec x j y).mp (of_decide_eq_true hh)
      exact congrArg some hj.2

/-- Recover reciprocal ports by scanning the neighbor's padded list. -/
def Lists.ports (L : Lists G p) : Ports G p where
  atPort := L.atPort
  ask := fun x i => do
    let y ← L.neighbor x i
    let j ← L.scan y x
    return (y, j)
  spec := by
    intro x i y j
    change (L.neighbor x i).bind (fun z => (L.scan z x).bind (fun k => some (z,k))) = some (y,j) ↔ _
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, k, hk, rfl, rfl⟩
      exact ⟨((L.spec _ _ _).mp hz).1, ((L.spec _ _ _).mp hz).2,
        ((L.scan_spec _ _ _).mp hk).2⟩
    · rintro ⟨ha, hi, hj⟩
      exact ⟨y, (L.spec _ _ _).mpr ⟨ha, hi⟩, j,
        (L.scan_spec _ _ _).mpr ⟨ha.symm, hj⟩, rfl, rfl⟩

/-- Forget the reciprocal port from each answer. -/
def Ports.lists (P : Ports G p) : Lists G p where
  atPort := P.atPort
  neighbor := fun x i => (P.ask x i).map Prod.fst
  spec := by
    intro x i y
    cases h : P.ask x i with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      rintro ⟨ha, hi⟩
      have := (P.spec x i y (P.atPort y x)).mpr ⟨ha, hi, rfl⟩
      rw [h] at this
      contradiction
    | some v =>
      rcases v with ⟨z, j⟩
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro he
        subst z
        exact ⟨((P.spec _ _ _ _).mp h).1, ((P.spec _ _ _ _).mp h).2.1⟩
      · rintro ⟨ha, hi⟩
        have hh := (P.spec x i y (P.atPort y x)).mpr ⟨ha, hi, rfl⟩
        rw [h] at hh
        exact congrArg Prod.fst (Option.some.inj hh)

theorem Ports.lists_ports (P : Ports G p) : P.lists.ports = P := by
  have he : P.lists.ports.ask = P.ask := by
    funext x i
    cases h : P.ask x i with
    | none =>
      cases hh : P.lists.ports.ask x i with
      | none => rfl
      | some v =>
        rcases v with ⟨y,j⟩
        have hs := (P.lists.ports.spec x i y j).mp hh
        have := (P.spec x i y j).mpr (by simpa [Lists.ports, Ports.lists] using hs)
        rw [h] at this
        contradiction
    | some v =>
      rcases v with ⟨y,j⟩
      apply (P.lists.ports.spec x i y j).mpr
      simpa [Lists.ports, Ports.lists] using (P.spec x i y j).mp h
  have ext (A B : Ports G p) (ha : A.atPort = B.atPort) (hb : A.ask = B.ask) :
      A = B := by
    cases A
    cases B
    simp_all only
  exact ext _ _ rfl he

end PathPrinting.Physical
