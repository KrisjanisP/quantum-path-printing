module

public import PathPrinting.SpanLabel
public import PathPrinting.BraidScale

@[expose] public section
namespace PathPrinting.Hidden
open Physical
variable {n K r u T : ℕ} {hk : K < n}

namespace Span

theorem Layout.answer (c : Layout hk r u) {ok} (h : PrintsMatrix hk ok) :
    ∃ a : Pair r → List (Fin n), (∀ x, ok (oracle c.f x) (a x)) ∧
      ∀ z, a z.1 ≠ a (flip r z).1 := by
  have ha (x : Pair r) : ∃ w, ok (oracle c.f x) w ∧
      ∀ i, c.f (hub false (Rail.leaf i)) ∈ w ↔ i = x.1 := by
    obtain ⟨p,hp,hw⟩ := h _ (c.valid x)
    exact ⟨p.support,hw,(c.forced x p hp).2⟩
  choose a hok hm using ha
  refine ⟨a,hok,fun z he => ?_⟩
  have ht := (hm z.1 z.1.1).mpr rfl
  rw [he] at ht
  exact Parity.other_ne z.1.1 z.2.1 ((hm _ _).mp ht).symm

theorem Layout.classical (c : Layout hk r u)
    (d : PMF (Tree (Fin n × Fin n) (Word 1) (List (Fin n)) T))
    (h : PrintsMatrix hk (Wins d)) : r*r ≤ 6*T := by
  have : Nonempty (Fin r) := ⟨⟨0,c.hr⟩⟩
  obtain ⟨a,hwin,hne⟩ := c.answer h
  have ht := Tree.randomized (oracle c.f) a (Fintype.card (Choice r)) 1 (by positivity)
    (Tree.weighted (oracle c.f) a (flip r) (fee c.f) 1 (by norm_num)
      (nonneg c.f) (fee_sum c.f) (charge c.f) hne) d hwin
  rw [Fintype.card_prod,Fintype.card_fin,mul_one] at ht
  exact_mod_cast ht

end Span

theorem short_matrix_classical (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)
    (hn : 64*K ≤ n) (d : PMF (Tree (Fin n × Fin n) (Word 1) (List (Fin n)) T))
    (h : PrintsMatrix hk (Wins d)) : n^2 ≤ 6144*T := by
  obtain ⟨r,u,b,hr,hu,hb,hl,hs,hsize⟩ := Span.dimensions hK hlog hn
  obtain ⟨c⟩ := Span.layout hk hr hu hb hl hs
  calc
    n^2 ≤ (32*r)^2 := Nat.pow_le_pow_left hsize _
    _ = 1024*(r*r) := by ring
    _ ≤ 6144*T := by have := c.classical d h; omega

end PathPrinting.Hidden
