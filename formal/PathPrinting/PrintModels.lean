module

public import PathPrinting.PrintAccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Ten Forest Physical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {R : Rules} {g n D : ℕ} {β α : ℝ}

/-- In the paid law, use an actual padded list for reported slots and
verification. Walk measurements still use the graph-indexed law. -/
theorem electrical_list (h : Public R g n β α) (hn : Fintype.card V = n)
    (hp : p.IsPath) (hd : DeletionCount p β) (hD : 0 < D) (hDn : D ≤ n)
    (hc : ∀ v, ports G v ≤ D) (L : Lists G (Nat.clog 2 D)) (draw run fee : ℕ) :
    let M := 2*(D:ℝ)*n
    p.length = G.dist s t ∧ Service (install R g n draw run fee) G (fun _ => 2*D) s t
      (List.finRange _) L.neighbor n M (quote n draw run fee n M)
      (quote n draw run fee (G.dist s t) M) ((n:ℝ)^(-α)) :=
  h.uniform hn hp hd hD hDn hc (listFetch_represents L) List.mem_finRange draw run fee

theorem electrical_slots (h : Public R g n β α) (hn : Fintype.card V = n)
    (hp : p.IsPath) (hd : DeletionCount p β) (hD : 0 < D) (hDn : D ≤ n)
    (hc : ∀ v, ports G v ≤ D) (P : Ports G (Nat.clog 2 D)) (draw run fee : ℕ) :
    let M := 2*(D:ℝ)*n
    p.length = G.dist s t ∧ Service (install R g n draw run fee) G (fun _ => 2*D) s t
      (List.finRange _) (slotFetch P) n M (quote n draw run fee n M)
      (quote n draw run fee (G.dist s t) M) ((n:ℝ)^(-α)) :=
  h.uniform hn hp hd hD hDn hc (slotFetch_represents P) List.mem_finRange draw run fee

/-- The slot is a vertex label. Reprice the public volume as 2 n^2. -/
theorem electrical_matrix (h : Public R g n β α) (hn : Fintype.card V = n)
    (hp : p.IsPath) (hd : DeletionCount p β) (test : V → V → Bool)
    (ht : ∀ u v, G.Adj u v ↔ test u v = true) (draw run fee : ℕ) :
    let M := 2*(n:ℝ)^2
    p.length = G.dist s t ∧ Service (install R g n draw run fee) G (fun _ => 2*n) s t
      Finset.univ.toList (matrixFetch test) n M (quote n draw run fee n M)
      (quote n draw run fee (G.dist s t) M) ((n:ℝ)^(-α)) := by
  intro M
  rw [show M = 2*(n:ℝ)*n by unfold M; ring]
  exact h.uniform hn hp hd h.order le_rfl (fun v => (ports_le G v).trans hn.le)
    (matrixFetch_represents test ht) (by simp) draw run fee

end PathPrinting.Electrical
