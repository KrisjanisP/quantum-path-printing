module

public import PathPrinting.SpanTree
public import PathPrinting.RailLeg

@[expose] public section
namespace PathPrinting.Hidden.Span
open Parity SimpleGraph

variable {r u n : ℕ}

private theorem heap_path_at (hr : 0 < r) (x : Pair r) (s : Bool)
    (t : ℕ) (i : Fin (4*r)) (hlo : 2^t ≤ i.val) (hhi : i.val < 2^(t+1)) :
    ∃ p : (graph (u := u) (n := n) x).Walk (root hr s) (hub s i),
      p.IsPath ∧ p.length = t ∧
      ∀ z ∈ p.support, ∃ k : Fin (4*r), z = hub s k ∧ (k = i ∨ k.val < 2^t) := by
  induction t generalizing i with
  | zero =>
    change 1 ≤ i.val at hlo
    change i.val < 2 at hhi
    let j : Fin (4*r) := ⟨1,by omega⟩
    have hij : i = j := Fin.ext (by change i.val = 1; omega)
    rw [hij]
    refine ⟨.nil,Walk.IsPath.nil,rfl,?_⟩
    intro z hz
    exact ⟨j,List.mem_singleton.mp hz,Or.inl rfl⟩
  | succ t ih =>
    rw [pow_succ] at hlo hhi
    have hv : 2 ≤ i.val := by
      have hpos : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
      omega
    let j : Fin (4*r) := ⟨i.val/2,by have := i.isLt; omega⟩
    have hjlo : 2^t ≤ j.val := by change 2^t ≤ i.val/2; omega
    have hjhi : j.val < 2^(t+1) := by change i.val/2 < 2^(t+1); omega
    obtain ⟨p,hp,hlen,hs⟩ := ih j hjlo hjhi
    have hbelow (z) (hz : z ∈ p.support) :
        ∃ k : Fin (4*r), z = hub s k ∧ k.val < 2^(t+1) := by
      obtain ⟨k,he,rfl | hk⟩ := hs z hz
      · exact ⟨j,he,hjhi⟩
      · exact ⟨k,he,hk.trans (hjlo.trans_lt hjhi)⟩
    have ha : (graph (u := u) (n := n) x).Adj (hub s j) (hub s i) :=
      adj.mpr (Or.inl (Link.fork s j i hv rfl))
    have hfresh : hub s i ∉ p.support := by
      intro hi
      obtain ⟨k,he,hk⟩ := hbelow _ hi
      have hik : i = k := (Prod.mk.inj (Sum.inl.inj he)).2
      rw [← hik] at hk
      rw [pow_succ] at hk
      omega
    refine ⟨p.concat ha,hp.concat hfresh ha,by rw [Walk.length_concat,hlen],?_⟩
    intro z hz
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
    rcases hz with hz | hz
    · obtain ⟨k,he,hk⟩ := hbelow z hz
      exact ⟨k,he,Or.inr hk⟩
    · exact ⟨i,hz,Or.inl rfl⟩

/-- In the root-to-leaf path, only the terminal index is at leaf depth. -/
theorem heap_path {h : ℕ} (hr : 0 < r) (hh : 2*r = 2^h)
    (x : Pair r) (s : Bool) (w : Row r) :
    ∃ p : (graph (u := u) (n := n) x).Walk (root hr s) (hub s (Rail.leaf w)),
      p.IsPath ∧ p.length = h ∧
      ∀ z ∈ p.support,
        ∃ k : Fin (4*r), z = hub s k ∧ (k = Rail.leaf w ∨ k.val < 2*r) := by
  have hlo : 2^h ≤ (Rail.leaf w).val := hh ▸ Rail.leaf_range w
  have hhi : (Rail.leaf w).val < 2^(h+1) := by
    rw [pow_succ,← hh]
    have := (Rail.leaf w).isLt
    omega
  simpa only [hh] using heap_path_at (u := u) (n := n) hr x s h (Rail.leaf w) hlo hhi

def tip (hu : 0 < u) : Point r u n := tail ⟨u-1,by omega⟩

private theorem tail_path_at (x : Pair r) (hu : 0 < u) (j : ℕ) (hj : j < u) :
    ∃ p : (graph (u := u) (n := n) x).Walk (tail ⟨0,hu⟩) (tail ⟨j,hj⟩),
      p.IsPath ∧ p.length = j ∧
      ∀ z ∈ p.support, ∃ k : Fin u, z = tail k ∧ k.val ≤ j := by
  induction j with
  | zero =>
    refine ⟨.nil,Walk.IsPath.nil,rfl,?_⟩
    intro z hz
    exact ⟨⟨0,hu⟩,List.mem_singleton.mp hz,le_rfl⟩
  | succ j ih =>
    have hj' : j < u := by omega
    obtain ⟨p,hp,hlen,hs⟩ := ih hj'
    have ha : (graph (u := u) (n := n) x).Adj (tail ⟨j,hj'⟩) (tail ⟨j+1,hj⟩) :=
      adj.mpr (Or.inl (Link.step ⟨j,hj'⟩ ⟨j+1,hj⟩ rfl))
    have hfresh : tail ⟨j+1,hj⟩ ∉ p.support := by
      intro hz
      obtain ⟨k,he,hk⟩ := hs _ hz
      have hval : j+1 = k.val := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj he))
      omega
    refine ⟨p.concat ha,hp.concat hfresh ha,by rw [Walk.length_concat,hlen],?_⟩
    intro z hz
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hz
    rcases hz with hz | hz
    · obtain ⟨k,he,hk⟩ := hs z hz
      exact ⟨k,he,hk.trans (Nat.le_succ j)⟩
    · exact ⟨⟨j+1,hj⟩,hz,le_rfl⟩

theorem tail_path (x : Pair r) (hu : 0 < u) :
    ∃ p : (graph (u := u) (n := n) x).Walk (tail ⟨0,hu⟩) (tip hu),
      p.IsPath ∧ p.length = u-1 ∧ ∀ z ∈ p.support, ∃ k : Fin u, z = tail k := by
  obtain ⟨p,hp,hlen,hs⟩ := tail_path_at (n := n) x hu (u-1) (by omega)
  refine ⟨p,hp,hlen,?_⟩
  intro z hz
  obtain ⟨k,he,_⟩ := hs z hz
  exact ⟨k,he⟩

end PathPrinting.Hidden.Span
