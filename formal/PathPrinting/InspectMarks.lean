module

public import PathPrinting.InspectOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph Finset

variable {V : Type} {T : SimpleGraph V} {a b : V} {p : T.Walk a b}
    {key : Sym2 V → ℕ} {k : ℕ}

/-- The starting position and the heads of the darts meeting the cutoff. -/
def marks (key : Sym2 V → ℕ) (k : ℕ) (p : T.Walk a b) : Finset ℕ :=
  insert 0 (((range p.length).filter (fun j => k ≤ key s(p.getVert j,p.getVert (j+1)))).image
    Nat.succ)

theorem marks_le {j : ℕ} (h : j ∈ marks key k p) : j ≤ p.length := by
  rw [marks, mem_insert] at h
  rcases h with rfl | h
  · exact Nat.zero_le _
  obtain ⟨t, ht, rfl⟩ := mem_image.mp h
  exact Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp ht).1)

theorem charge_marks (key : Sym2 V → ℕ) (cut : ℕ → ℕ) (w : ℕ → V → ℝ)
    (i : ℕ) (p : T.Walk a b) :
    charge key cut w i p = ∑ j ∈ marks key (cut (i+1)) p, w i (p.getVert j) := by
  let f (d : T.Dart) : ℝ := if cut (i+1) ≤ key d.edge then w i d.snd else 0
  let g (j : ℕ) : ℝ :=
    if cut (i+1) ≤ key s(p.getVert j,p.getVert (j+1)) then w i (p.getVert (j+1)) else 0
  have hs : (p.darts.map f).sum = ∑ j ∈ range p.length, g j := calc
    (p.darts.map f).sum = ∑ j : Fin p.darts.length, f p.darts[j.val] := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    _ = ∑ j : Fin p.darts.length, g j := by
      apply sum_congr rfl
      intro j _
      rw [Walk.darts_getElem_eq_getVert j.val j.isLt]
      rfl
    _ = ∑ j ∈ range p.length, g j := by
      rw [Fin.sum_univ_eq_sum_range, Walk.length_darts]
  have hzero :
      0 ∉ (((range p.length).filter
        (fun j => cut (i+1) ≤ key s(p.getVert j,p.getVert (j+1)))).image Nat.succ) := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    exact Nat.succ_ne_zero j hj
  rw [marks, sum_insert hzero, sum_image Nat.succ_injective.injOn, sum_filter]
  simpa only [charge, Walk.getVert_zero, f, g, Nat.succ_eq_add_one] using
    congrArg (fun x => w i a + x) hs

variable [DecidableEq V]

theorem marks_card (hp : p.IsPath) (key : Sym2 V → ℕ) (k : ℕ) :
    (marks key k p).card = 1 + high key k p := by
  let g : Gauge V :=
    ⟨key, fun _ => k, 0, fun _ x y => Paid.ret (x,y), fun _ _ _ _ => Paid.ret false⟩
  have h := charge_eq (g := g) (i := 0) (A := 1) hp
  rw [charge_marks, sum_const, nsmul_eq_mul, mul_one, mul_one] at h
  change ((marks key k p).card : ℝ) = 1 + (high key k p : ℝ) at h
  exact_mod_cast h

theorem marks_window (hp : p.IsPath) (key : Sym2 V → ℕ) (k R i : ℕ) :
    ∃ (x y : V) (q : T.Walk x y), q.IsSubwalk p ∧ q.length ≤ 2*R ∧
      ((marks key k p).filter (fun j => j < i+R ∧ i < j+R)).card ≤ 1 + high key k q := by
  let d := i-R
  let q := (p.drop d).take (2*R)
  have hq : q.IsSubwalk p := ((p.drop d).isSubwalk_take _).trans (p.isSubwalk_drop _)
  have hlen : q.length = min (2*R) (p.length - d) := by
    simp only [q, Walk.take_length, Walk.drop_length]
  refine ⟨_, _, q, hq, by rw [hlen]; exact min_le_left _ _, ?_⟩
  rw [← marks_card (Walk.isPath_of_isSubwalk hq hp)]
  have hget (m : ℕ) (hm : m ≤ 2*R) : q.getVert m = p.getVert (d+m) := by
    dsimp only [q]
    rw [Walk.take_getVert, min_eq_right hm, Walk.drop_getVert]
  have hlow {j : ℕ} (h : i < j+R) : d ≤ j := by
    dsimp [d]
    omega
  apply card_le_card_of_injOn (fun j : ℕ => j-d)
  · intro j hj
    change j ∈ (marks key k p).filter _ at hj
    obtain ⟨hj, hupper, hlower⟩ := mem_filter.mp hj
    have hjlen := marks_le hj
    have hjd := hlow hlower
    have hjR : j-d ≤ 2*R := by
      dsimp [d]
      omega
    change j-d ∈ marks key k q
    rw [marks, mem_insert]
    by_cases h : j = d
    · exact Or.inl (by omega)
    right
    rw [marks, mem_insert] at hj
    rcases hj with hj | hj
    · omega
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    have hk := (mem_filter.mp ht).2
    have hdt : d ≤ t := by omega
    have hfst : q.getVert (t-d) = p.getVert t := by
      rw [hget _ (by omega), Nat.add_sub_of_le hdt]
    have hsnd : q.getVert (t-d+1) = p.getVert (t+1) := by
      rw [hget _ (by omega)]
      congr 1
      omega
    refine mem_image.mpr ⟨t-d, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, by omega⟩
    · rw [hlen]
      exact lt_min (by omega) (by omega)
    · rwa [hfst, hsnd]
  · intro l hl j hj he
    change l-d = j-d at he
    have hl' := hlow (mem_filter.mp hl).2.2
    have hj' := hlow (mem_filter.mp hj).2.2
    omega

end PathPrinting.Blocks.Inspection
