module

public import PathPrinting.KruskalDescent

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph

variable {V : Type} {T : SimpleGraph V} {a b u v : V}

/-- Charge the starting vertex and the head of each dart that meets the cutoff. -/
def charge (key : Sym2 V → ℕ) (cut : ℕ → ℕ) (w : ℕ → V → ℝ)
    (i : ℕ) (p : T.Walk a b) : ℝ :=
  w i a + (p.darts.map (fun d => if cut (i + 1) ≤ key d.edge then w i d.snd else 0)).sum

def toll (key : Sym2 V → ℕ) (cut : ℕ → ℕ) (w : ℕ → V → ℝ)
    (j : ℕ) (p : T.Walk a b) : ℝ :=
  ∑ i ∈ Finset.range j, charge key cut w i p

variable {key : Sym2 V → ℕ} {cut : ℕ → ℕ} {w : ℕ → V → ℝ} {j : ℕ}

theorem toll_split (hc : Monotone cut) (hk : cut j ≤ key s(u,v))
    (l : T.Walk a u) (he : T.Adj u v) (r : T.Walk v b) :
    toll key cut w j (l.append (r.cons he)) = toll key cut w j l + toll key cut w j r := by
  unfold toll
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hik : cut (i + 1) ≤ key (⟨(u,v), he⟩ : T.Dart).edge :=
    (hc (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hk
  simp only [charge, Walk.darts_append, Walk.darts_cons, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons, ite_eq_left hik, add_assoc]

theorem toll_step {p : T.Walk a b} (h : ∀ e ∈ p.edges, key e < cut (j + 1)) :
    toll key cut w (j + 1) p = w j a + toll key cut w j p := by
  have hz : (p.darts.map (fun d => if cut (j + 1) ≤ key d.edge then w j d.snd else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have he : d.edge ∈ p.edges := by
      rw [Walk.edges_eq_map_darts]
      exact List.mem_map_of_mem hd
    exact ite_eq_right (not_le_of_gt (h _ he))
  have hcharge : charge key cut w j p = w j a := by
    rw [charge, hz, add_zero]
  simp only [toll, Finset.sum_range_succ, hcharge, add_comm]

theorem toll_nonneg (hw : ∀ i v, 0 ≤ w i v) (j : ℕ) (p : T.Walk a b) :
    0 ≤ toll key cut w j p := by
  unfold toll
  refine Finset.sum_nonneg (fun i _ => add_nonneg (hw i a) (List.sum_nonneg ?_))
  intro x hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
  split
  · exact hw i d.snd
  · exact le_rfl

end PathPrinting.Blocks.Inspection
