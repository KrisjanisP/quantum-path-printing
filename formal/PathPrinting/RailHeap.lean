module

public import PathPrinting.RailGraph

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity

private theorem heap_path_at {r q b n : ℕ} (hr : 0 < r) (x : Board r q b) (s : Bool)
    (t : ℕ) (i : Fin (4*r)) (hlo : 2^t ≤ i.val) (hhi : i.val < 2^(t+1)) :
    ∃ p : (graph x (n := n)).Walk (root hr s) (hub s i),
      p.IsPath ∧ p.length = t ∧
        ∀ u ∈ p.support, ∃ k : Fin (4*r), u = hub s k ∧ k.val ≤ i.val := by
  induction t generalizing i with
  | zero =>
    change 1 ≤ i.val at hlo
    change i.val < 2 at hhi
    let j : Fin (4*r) := ⟨1,by omega⟩
    have hij : i = j := Fin.ext (by change i.val = 1; omega)
    rw [hij]
    refine ⟨.nil,SimpleGraph.Walk.IsPath.nil,rfl,?_⟩
    intro u hu
    exact ⟨j,List.mem_singleton.mp hu,le_rfl⟩
  | succ t ih =>
    rw [pow_succ] at hlo hhi
    have hv : 2 ≤ i.val := by
      have hpos : 0 < (2:ℕ)^t := Nat.pow_pos (by decide)
      omega
    let j : Fin (4*r) := ⟨i.val/2,by have := i.isLt; omega⟩
    have hjlo : 2^t ≤ j.val := by change 2^t ≤ i.val/2; omega
    have hjhi : j.val < 2^(t+1) := by change i.val/2 < 2^(t+1); omega
    have hji : j.val < i.val := by change i.val/2 < i.val; omega
    obtain ⟨p,hp,hlen,hs⟩ := ih j hjlo hjhi
    have ha : (graph x (n := n)).Adj (hub s j) (hub s i) :=
      adj.mpr (Or.inl (Link.fork s j i hv rfl))
    have hfresh : hub s i ∉ p.support := by
      intro hi
      obtain ⟨k,he,hk⟩ := hs _ hi
      have hik : i = k := (Prod.mk.inj (Sum.inl.inj he)).2
      rw [← hik] at hk
      omega
    refine ⟨p.concat ha,hp.concat hfresh ha,by rw [SimpleGraph.Walk.length_concat,hlen],?_⟩
    intro u hu
    rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hu
    rcases hu with hu | hu
    · obtain ⟨k,he,hk⟩ := hs u hu
      exact ⟨k,he,hk.trans hji.le⟩
    · exact ⟨i,hu,le_rfl⟩

theorem heap_path {r q b n h : ℕ} (hr : 0 < r) (hh : 2*r = 2^h)
    (x : Board r q b) (s : Bool) (w : Row r) :
    ∃ p : (graph x (n := n)).Walk (root hr s) (hub s (leaf w)),
      p.IsPath ∧ p.length = h ∧ ∀ u ∈ p.support, ∃ i : Fin (4*r), u = hub s i := by
  have hlo : 2^h ≤ (leaf w).val := hh ▸ leaf_range w
  have hhi : (leaf w).val < 2^(h+1) := by
    rw [pow_succ,← hh]
    have := (leaf w).isLt
    omega
  obtain ⟨p,hp,hlen,hs⟩ := heap_path_at (n := n) hr x s h (leaf w) hlo hhi
  refine ⟨p,hp,hlen,?_⟩
  intro u hu
  obtain ⟨i,he,_⟩ := hs u hu
  exact ⟨i,he⟩

end PathPrinting.Hidden.Rail
