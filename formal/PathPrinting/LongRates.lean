module

public import PathPrinting.LongModel
public import PathPrinting.LongScale
public import PathPrinting.HiddenBound
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace PathPrinting.Hidden
open Physical Adversary

variable {K n D T : ℕ} {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- Fixed terminals 0 and K. The strategy may depend on K itself.
Success is tested on *some* simple path, with no restriction on its length. -/
def PrintsLists (hk : K < n)
    (ok : (Request n 2 → Neighbor n) → List (Fin n) → Prop) : Prop :=
  ∀ G, Instance G (first hk) (last hk) K →
    ∀ L : Lists G 2, Packed L →
      ∃ w : G.Walk (first hk) (last hk), w.IsPath ∧ ok (lists L) w.support

abbrev width (D : ℕ) := Nat.clog 2 D

def PrintsSlots (hk : K < n) (D : ℕ)
    (ok : (Request n (width D) → Reply n (width D)) → List (Fin n) → Prop) : Prop :=
  ∀ G, Instance G (first hk) (last hk) K →
    ∀ P : Ports G (width D), Padded P D →
      ∃ w : G.Walk (first hk) (last hk), w.IsPath ∧ ok (slots P) w.support

variable {hk : K < n} (hK : 4 ≤ K) (hn : n ≤ 64*K)

include hK in
theorem PrintsLists.forced {ok} (h : PrintsLists hk ok) (x : Tape (K/4) 1) :
    ok (lists (wiring hk (Nat.mul_div_le K 4) (by decide : 0 < 1)
      (by decide : 1 < 2^2) x).lists) (route hk (Nat.mul_div_le K 4) x) := by
  have hpos : 0 < K := by omega
  obtain ⟨w,hw,ha⟩ := h _ (instance_graph hk (Nat.mul_div_le K 4) hpos x) _
    (packed hk _ hpos x)
  rw [← route_spec hk _ x w hw]
  exact ha

theorem room (hd : 3 ≤ D) : D-1 < 2^width D :=
  lt_of_lt_of_le (by omega : D-1 < D) (Nat.le_pow_clog (by decide) D)

include hK in
theorem PrintsSlots.forced (hd : 3 ≤ D) {ok} (h : PrintsSlots hk D ok) (x : Tape (K/4) (D-1)) :
    ok (slots (wiring hk (Nat.mul_div_le K 4) (by omega : 0 < D-1)
      (room hd) x)) (route hk (Nat.mul_div_le K 4) x) := by
  obtain ⟨w,hw,ha⟩ := h _ (instance_graph hk (Nat.mul_div_le K 4) (by omega) x) _
    (padded hk _ x (by omega) (room hd) (by omega))
  rw [← route_spec hk _ x w hw]
  exact ha

include hK hn

theorem long_list_quantum (c : Circuit (Request n 2) (Neighbor n) H J (List (Fin n)))
    (h : PrintsLists hk (c.Wins T)) : Real.sqrt ((n:ℝ)*K) ≤ 4608*T :=
  list_quantum_scale hK hn (quantum_bound
    (lists_local hk (Nat.mul_div_le K 4) (by omega) (by decide : 0 < 1) (by decide : 1 < 2^2))
    (by omega) (by decide) _ (route_ne hk _) c (h.forced hK))

theorem long_list_classical (d : PMF (Tree (Request n 2) (Neighbor n) (List (Fin n)) T))
    (h : PrintsLists hk (Wins d)) : n ≤ 3072*T :=
  list_classical_scale hK hn (classical_bound
    (lists_local hk (Nat.mul_div_le K 4) (by omega) (by decide : 0 < 1) (by decide : 1 < 2^2))
    (by decide) _ (route_ne hk _) d (h.forced hK))

theorem long_slots_quantum (hd : 3 ≤ D)
    (c : Circuit (Request n (width D)) (Reply n (width D)) H J (List (Fin n)))
    (h : PrintsSlots hk D (c.Wins T)) : Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T :=
  slots_quantum_scale hK hn hd (quantum_bound
    (slots_local hk (Nat.mul_div_le K 4) (by omega) (by omega) (room hd))
    (by omega) (by omega) _ (route_ne hk _) c (h.forced hK hd))

theorem long_slots_classical (hd : 3 ≤ D)
    (d : PMF (Tree (Request n (width D)) (Reply n (width D)) (List (Fin n)) T))
    (h : PrintsSlots hk D (Wins d)) : n*D ≤ 6144*T :=
  slots_classical_scale hK hn hd (classical_bound
    (slots_local hk (Nat.mul_div_le K 4) (by omega) (by omega) (room hd))
    (by omega) _ (route_ne hk _) d (h.forced hK hd))

end PathPrinting.Hidden
