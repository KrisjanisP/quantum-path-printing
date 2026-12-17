module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace PathPrinting.Hidden

open SimpleGraph

variable {n : ℕ}

/-- `f` maps labels to positions. Positions `0` through `K` form a chain;
vertices at higher positions are isolated. -/
def chain (K : ℕ) (f : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (f u).val ≤ K ∧ (f v).val ≤ K ∧
    ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val)
  symm := ⟨by
    intro u v h
    exact ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases h.2.2 with h | h <;> omega⟩

theorem chain_adj {K : ℕ} {f : Equiv.Perm (Fin n)} {u v : Fin n} :
    (chain K f).Adj u v ↔ (f u).val ≤ K ∧ (f v).val ≤ K ∧
      ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val) :=
  Iff.rfl

theorem chain_acyclic (K : ℕ) (f : Equiv.Perm (Fin n)) : (chain K f).IsAcyclic := by
  let g : chain K f →g pathGraph n :=
    ⟨f, fun h => pathGraph_adj.mpr (chain_adj.mp h).2.2⟩
  exact (isAcyclic_pathGraph n).comap g f.injective

theorem chain_degree (K : ℕ) (f : Equiv.Perm (Fin n)) (u : Fin n)
    [Fintype ((chain K f).neighborSet u)] : (chain K f).degree u ≤ 2 := by
  classical
  let side (v : (chain K f).neighborSet u) : Bool := decide ((f u).val + 1 = (f v).val)
  have hinj : Function.Injective side := by
    intro x y hxy
    have hx := (chain_adj.mp x.property).2.2
    have hy := (chain_adj.mp y.property).2.2
    apply Subtype.ext
    apply f.injective
    apply Fin.ext
    by_cases h₁ : (f u).val + 1 = (f x).val <;>
      by_cases h₂ : (f u).val + 1 = (f y).val
    all_goals simp [side, h₁, h₂] at hxy
    all_goals omega
  rw [← card_neighborSet_eq_degree]
  simpa using Fintype.card_le_of_injective side hinj

theorem chain_path {K : ℕ} (f : Equiv.Perm (Fin n)) {s t : Fin n}
    (hs : (f s).val = 0) (ht : (f t).val = K) :
    ∃ p : (chain K f).Walk s t, p.IsPath ∧ p.length = K ∧
      ∀ j ≤ K, (f (p.getVert j)).val = j := by
  have hKn : K < n := ht ▸ (f t).isLt
  have suffix (i : ℕ) (hi : i ≤ K) :
      ∀ u : Fin n, (f u).val = i →
        ∃ p : (chain K f).Walk u t, p.length = K - i ∧
          ∀ j ≤ K - i, (f (p.getVert j)).val = i + j := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro u hu
      have hut : u = t := f.injective (Fin.ext (hu.trans ht.symm))
      subst u
      refine ⟨.nil, by simp, ?_⟩
      intro j hj
      have hj₀ : j = 0 := by omega
      simp [hj₀, ht]
    | of_succ i hi ih =>
      intro u hu
      let v : Fin n := f.symm ⟨i + 1, by omega⟩
      have hv : (f v).val = i + 1 := by simp [v]
      have huv : (chain K f).Adj u v :=
        chain_adj.mpr ⟨by omega, by omega, Or.inl (by omega)⟩
      obtain ⟨p, hp, hpos⟩ := ih v hv
      refine ⟨p.cons huv, by rw [Walk.length_cons, hp]; omega, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hu
      | succ j =>
        rw [Walk.getVert_cons_succ, hpos j (by omega)]
        omega
  obtain ⟨p, hp, hpos⟩ := suffix 0 (Nat.zero_le K) s hs
  have hpK : p.length = K := by simpa using hp
  have hpos' (j : ℕ) (hj : j ≤ K) : (f (p.getVert j)).val = j := by
    simpa using hpos j (by simpa using hj)
  refine ⟨p, (p.isPath_iff_injective_get_support).mpr ?_, hpK, hpos'⟩
  intro i j hij
  have hlen : p.support.length = K + 1 := by rw [p.length_support, hpK]
  have hle (k : Fin p.support.length) : k.val ≤ K :=
    Nat.le_of_lt_succ (lt_of_lt_of_eq k.isLt hlen)
  change p.support[i.val] = p.support[j.val] at hij
  rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hij
  apply Fin.ext
  rw [← hpos' i.val (hle i), ← hpos' j.val (hle j), hij]

/-- Every simple walk between the specified ends gives the same order of labels. -/
theorem chain_support {K : ℕ} (f : Equiv.Perm (Fin n)) {s t : Fin n}
    (hs : (f s).val = 0) (ht : (f t).val = K)
    (p : (chain K f).Walk s t) (hp : p.IsPath) :
    p.length = K ∧ ∀ (j : ℕ) (hj : j < p.support.length), (f (p.support[j]'hj)).val = j := by
  obtain ⟨q, hq, hlen, hpos⟩ := chain_path f hs ht
  have hpq : p = q := congrArg Subtype.val <|
    ((chain_acyclic K f).subsingleton_path s t).elim ⟨p, hp⟩ ⟨q, hq⟩
  subst p
  refine ⟨hlen, fun j hj => ?_⟩
  rw [q.support_getElem_eq_getVert]
  apply hpos
  rw [q.length_support, hlen] at hj
  omega

theorem chain_dist {K : ℕ} (f : Equiv.Perm (Fin n)) {s t : Fin n}
    (hs : (f s).val = 0) (ht : (f t).val = K) : (chain K f).dist s t = K := by
  obtain ⟨p, _, _, _⟩ := chain_path f hs ht
  obtain ⟨q, hq, hlen⟩ := p.reachable.exists_path_of_dist
  exact hlen.symm.trans (chain_support f hs ht q hq).1

end PathPrinting.Hidden
