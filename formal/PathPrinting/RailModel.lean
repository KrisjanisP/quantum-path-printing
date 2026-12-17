module

public import PathPrinting.RailPort
public import PathPrinting.RailRoute
public import PathPrinting.ParityTree
public import PathPrinting.ParityBound

@[expose] public section
namespace PathPrinting.Hidden.Rail.Chart
open Adversary Parity

variable {r q b n K T D : ℕ} {hk : K < n} (c : Chart hk r q)
    {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]

theorem list_solution {ok} (h : PrintsLists hk ok) :
    ∃ answer, Reveals answer ∧ ∀ (x : Board r q 1) w, Full x w →
      ok (lists (c.wiring Banks.list x).install.lists) (answer x) :=
  c.solves (fun _ _ hx => h _ (c.valid hx) _ (c.packed _))

theorem slots_solution {ok} (a : Banks b (width D) D) (h : PrintsSlots hk D ok) :
    ∃ answer, Reveals answer ∧ ∀ (x : Board r q b) w, Full x w →
      ok (slots (c.wiring a x).install) (answer x) :=
  c.solves (fun _ _ hx => h _ (c.valid hx) _ (c.padded a _))

include c

theorem slots_quantum (hq : 0 < q) (a : Banks b (width D) D)
    (z : Circuit (Request n (width D)) (Reply n (width D)) H J (List (Fin n)))
    (h : PrintsSlots hk D (z.Wins T)) : (q:ℝ)*Real.sqrt ((r*b:ℕ):ℝ) ≤ 72*T := by
  obtain ⟨_,ha,ho⟩ := c.slots_solution a h
  exact quantum (c.slots_access a) c.hr hq a.hb ha z ho

theorem slots_classical (hq : 0 < q) (a : Banks b (width D) D)
    (d : PMF (Tree (Request n (width D)) (Reply n (width D)) (List (Fin n)) T))
    (h : PrintsSlots hk D (Wins d)) : r*q*b ≤ 6*T := by
  obtain ⟨_,ha,ho⟩ := c.slots_solution a h
  exact Parity.classical_bound (c.slots_access a) c.hr hq a.hb ha d ho

theorem list_quantum (hq : 0 < q) (z : Circuit (Request n 2) (Neighbor n) H J (List (Fin n)))
    (h : PrintsLists hk (z.Wins T)) : (q:ℝ)*Real.sqrt ((r*1:ℕ):ℝ) ≤ 72*T := by
  obtain ⟨_,ha,ho⟩ := c.list_solution h
  exact quantum c.list_access c.hr hq (by decide) ha z ho

theorem list_classical (hq : 0 < q) (d : PMF (Tree (Request n 2) (Neighbor n) (List (Fin n)) T))
    (h : PrintsLists hk (Wins d)) : r*q*1 ≤ 6*T := by
  obtain ⟨_,ha,ho⟩ := c.list_solution h
  exact Parity.classical_bound c.list_access c.hr hq (by decide) ha d ho

end PathPrinting.Hidden.Rail.Chart
