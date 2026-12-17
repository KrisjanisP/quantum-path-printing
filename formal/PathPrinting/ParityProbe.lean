module

public import PathPrinting.OffRun
public import PathPrinting.ParityMove

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Parity

variable {r q b T : ℕ} {I A R : Type} {O : Board r q b → I → A}
    (p : Access O) (t : Tree I A R T)

def hit (z : Base r q b × Key r q b) : ℝ :=
  if z.2 ∈ t.probes p.site (O z.1.val) then 1 else 0

theorem hit_sum (x : Base r q b) : ∑ k, hit p t (x,k) ≤ T := by
  unfold hit
  rw [Finset.sum_boole]
  simpa using (show ((t.probes p.site (O x.val)).card:ℝ) ≤ T by
    exact_mod_cast t.probes_card p.site (O x.val))

include p in
theorem fork (x y : Board r q b) :
    (t.run (O x) = t.run (O y) ∧ t.probes p.site (O x) = t.probes p.site (O y)) ∨
      ∃ a, look x a ≠ look y a ∧
        a ∈ t.probes p.site (O x) ∧ a ∈ t.probes p.site (O y) := by
  rcases t.couple p.site (O x) (O y) (fun _ h => (different_site p h).imp
    (fun _ ha => ha.1)) with h | ⟨i,a,h,ha,hu,hv⟩
  · exact Or.inl h
  · obtain ⟨k,hk,hne⟩ := different_site p h
    rw [Option.some.inj (hk.symm.trans ha)] at hne
    exact Or.inr ⟨a,hne,hu,hv⟩

def trial (z : Base r q b × Key r q b) := plant z.1.val z.2.1 z.2.2.1

/-- Either the blank transcript already gives the same answer, or a
proposed site is read on one of two coupled blank runs. -/
theorem probe (z : Base r q b × Key r q b) :
    t.run (O (trial z)) = t.run (O z.1.val) ∨
      z.2 ∈ t.probes p.site (O z.1.val) ∨
      (exchange r q b z).2 ∈ t.probes p.site (O (exchange r q b z).1.val) := by
  rcases fork p t z.1.val (trial z) with he | ⟨a,ha,hx,_⟩
  · exact Or.inl he.1.symm
  right
  rw [plant_cover _ z.2 a ha,← exchange_key z] at hx
  rcases fork p t z.1.val (exchange r q b z).1.val with he | ⟨c,hc,u,v⟩
  · exact Or.inr (he.2 ▸ hx)
  rcases exchange_cover z c hc with h|h
  · exact Or.inl (h ▸ u)
  · exact Or.inr (h ▸ v)

theorem win_le (answer : Board r q b → R) (z : Base r q b × Key r q b) :
    win (t.run (O (trial z))) (answer (trial z)) ≤
      win (t.run (O z.1.val)) (answer (trial z)) + hit p t z + hit p t (exchange r q b z) := by
  classical
  rcases probe p t z with h|h|h
  · rw [h]
    unfold hit
    split_ifs <;> linarith
  · unfold hit win
    rw [ite_eq_left h]
    split_ifs <;> norm_num
  · unfold hit win
    rw [ite_eq_left h]
    split_ifs <;> norm_num

end PathPrinting.Hidden.Parity
