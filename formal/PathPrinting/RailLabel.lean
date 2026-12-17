module

public import PathPrinting.RailForest

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity SimpleGraph Forest

variable {r q b n K : ℕ} {hk : K < n}

/-- Choose the layout and label permutation before the bits and locations. -/
structure Chart (hk : K < n) (r q : ℕ) where
  hr : 0 < r
  h : ℕ
  depth : 2*r = 2^h
  length : K = h+1+q+1+h
  f : Point r q n ≃ Fin n
  start : f (root hr false) = first hk
  finish : f (root hr true) = last hk

theorem chart_exists {h : ℕ} (hk : K < n) (hr : 0 < r) (hh : 2*r = 2^h)
    (hl : K = h+1+q+1+h) (hn : 4*r*(q+3) ≤ n) : Nonempty (Chart hk r q) := by
  obtain ⟨f,hs,ht⟩ := names hr hk (by omega) hn
  exact ⟨⟨hr,h,hh,hl,f,hs,ht⟩⟩

namespace Chart
variable (c : Chart hk r q)

def display (x : Board r q b) := SimpleGraph.comap c.f.symm (graph x)

theorem displayed (x : Board r q b) (u v : Fin n) :
    (c.display x).Adj u v ↔ (graph x).Adj (c.f.symm u) (c.f.symm v) := Iff.rfl

theorem degree (x : Board r q b) (u : Fin n) :
    ports (c.display x) u = count b (c.f.symm u) := by
  classical
  rw [← degree_eq x,ports_eq_degree,ports_eq_degree]
  exact ((Iso.comap c.f.symm (graph x)).degree_eq u).symm

theorem forest {x : Board r q b} {w : Row r} (hx : Full x w) : (c.display x).IsAcyclic :=
  (Iso.comap c.f.symm _).isAcyclic_iff.mpr (acyclic hx)

def write (x : Board r q b) : graph (n := n) x →g c.display x :=
  ⟨c.f,fun h => by rw [displayed,Equiv.symm_apply_apply,Equiv.symm_apply_apply]; exact h⟩

end Chart
end PathPrinting.Hidden.Rail
