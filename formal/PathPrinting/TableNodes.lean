module

public import PathPrinting.TableShape
public import PathPrinting.NeighborDebit

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Paid

variable {V : Type} [Fintype V] [LinearOrder V] {c : V → ℕ}

private theorem seq_result {X Y : Type} (p : Paid X) (f : X → Paid Y)
    (Q : Y → Prop) (h : ∀ x y i, (y,i) ∈ (f x).support → Q y)
    {y : Y} {i : ℕ} (hy : (y,i) ∈ (p.seq f).support) : Q y := by
  obtain ⟨⟨x,j⟩,_,hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  obtain ⟨⟨z,k⟩,hz,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
  have : z = y := congrArg Prod.fst he
  subst z
  exact h x y k hz

omit [Fintype V] in
private theorem pick_card (B : Bank V c) (r : ℕ) (G : SimpleGraph V) (x : V)
    (b A : ℕ) (γ J : ℝ) {n : ℕ} (d : Fin n → Option G.edgeSet)
    (u : Fin n → Check V) {Z : Finset V} {i : ℕ}
    (h : (Z,i) ∈ (pickSlots B r G x b A γ J d u).support) : Z.card ≤ A := by
  classical
  unfold pickSlots at h
  dsimp only at h
  split at h
  · obtain ⟨⟨a,k⟩,ha,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have he' : a.getD ∅ = Z := congrArg Prod.fst he
    cases a with
    | none => simp at he'; subst Z; simp
    | some S =>
      simp only [Option.getD_some] at he'
      subst Z
      exact boundedExplore_card (fresh B r) (by simpa [watch, scan] using ha)
  · have : Z = ∅ := (show Z = ∅ ∧ i = 0 by simpa [ret] using h).1
    subst Z
    simp

private theorem serve_card (P : Settings) (B : Bank V c) (r : ℕ)
    (G : SimpleGraph V) (b A : ℕ) (x y : V) {Z : Finset V} {i : ℕ}
    (h : (Z,i) ∈ (P.serveSlots B r G b A x y).support) : Z.card ≤ A := by
  unfold Settings.serveSlots at h
  apply seq_result _ _ _ (fun H Z i h => ?_) h
  apply seq_result _ _ _ (fun q Z i h => ?_) h
  unfold Settings.probeSlots surveySlots at h
  apply seq_result _ _ _ (fun d Z i h => ?_) h
  apply seq_result _ _ _ (fun u Z i h => ?_) h
  exact pick_card B r G x b A _ _ d u h

omit [Fintype V] in
private theorem grid_small (B : Bank V c) (r A R : ℕ) (X Y : Finset V)
    (hx : X.card ≤ A) (hy : Y.card ≤ A) {g : Grid V} {i : ℕ}
    (h : (g,i) ∈ (queryGrid (fun u => findTail B r A u R) X Y).support) :
    Table.Small A R 0 g := by
  obtain ⟨⟨v,j⟩,hv,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  have he' : repliesGrid (pairKeys X Y) v = g := congrArg Prod.fst he
  subst g
  refine ⟨?_, ?_⟩
  · simpa [repliesGrid, pairKeys_length] using Nat.mul_le_mul hx hy
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨t,ht⟩ := collect_support hv k
    have hl := findTail_length B r A _ _ R ht
    simp only [pow_zero, Nat.mul_one]
    exact ⟨hl, by intro l h; cases h; exact hl⟩

theorem Settings.ask_safe (P : Settings) (G : SimpleGraph V) (B : Bank V c)
    (r b A : ℕ) (α : ℝ) : Table.Safe (P.askSlots B r G b A α) A (baseRadius b α) := by
  classical
  intro X Y hx hy q i h
  unfold Settings.askSlots nodeSlots at h
  split at h
  · apply seq_result _ _ _ (fun a q i h => ?_) h
    cases a with
    | none =>
      have : q = .inl [] := (show q = .inl [] ∧ i = 0 by simpa [ret] using h).1
      subst q
      exact Table.Small.empty
    | some S =>
      dsimp only at h
      split at h
      · obtain ⟨⟨g,j⟩,hg,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        have : Sum.inl g = q := congrArg Prod.fst he
        subst q
        exact grid_small B r A _ X Y hx hy hg
      · obtain ⟨⟨Z,j⟩,hZ,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
        have : Sum.inr Z = q := congrArg Prod.fst he
        subst q
        exact serve_card P B r G b A _ _ hZ
  · have : q = .inl [] := (show q = .inl [] ∧ i = 0 by simpa [ret] using h).1
    subst q
    exact Table.Small.empty

theorem Settings.ask_productive (P : Settings) (G : SimpleGraph V) (B : Bank V c)
    {r A : ℕ} (hc : ∀ v, 0 < c v) (hr : 0 < r) (ha : 1 ≤ A)
    (b : ℕ) (α : ℝ) : Table.Productive (P.askSlots B r G b A α) := by
  classical
  intro X Y Z i hZ h
  by_cases hn : X.Nonempty ∧ Y.Nonempty
  · exact node_debits hc hr ha B b α _ X Y hn.1 hn.2 _ h
  · simp [Settings.askSlots, nodeSlots, hn, ret] at h

end PathPrinting.Balls
