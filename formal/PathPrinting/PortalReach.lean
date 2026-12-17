module

public import PathPrinting.PortalCall

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal

theorem middle {V : Type} [DecidableEq V] {G : SimpleGraph V} {x y a b : V}
    {H w L : ℕ} (hs : Kruskal.Balanced G x y w (a,b)) (hd : Near G x y H) :
    Near G a b H ∧ ∃ S, Block (core G x y) S ∧ History G x a b S H L w [] := by
  obtain ⟨t, ht⟩ := hd
  obtain ⟨p, hp⟩ := t.reachable.exists_walk_length_eq_dist
  have hlen : p.length ≤ H := hp ▸ (dist_le t).trans ht
  obtain ⟨r, u, hru, hu, ha, hb, _, _⟩ := hs.order p hp
  have hball (i : ℕ) (hi : i ≤ p.length) : ClockReuse.Ball G x (p.getVert i) H := by
    refine ⟨p.take i, Walk.isPath_of_isSubwalk (p.isSubwalk_take i)
      (p.isPath_of_length_eq_dist hp), ?_⟩
    have htake : (p.take i).length ≤ H := by
      rw [Walk.take_length, Nat.min_eq_left hi]
      exact hi.trans hlen
    exact_mod_cast htake
  refine ⟨?_, ?_⟩
  · obtain ⟨q, _, hq⟩ := GraphFlow.segment_exists p hru.le hu
    have hnear : Near G (p.getVert r) (p.getVert u) H :=
      ⟨q, hq.le.trans ((Nat.sub_le u r).trans (hu.trans hlen))⟩
    simpa only [ha, hb] using hnear
  · obtain ⟨S, hS, hSa, hSb⟩ := hs.block
    exact ⟨S, hS, History.beginAt hSa hSb
      (by simpa only [ha] using hball r (hru.le.trans hu))
      (by simpa only [hb] using hball u hu)⟩

end PathPrinting.Blocks.Portal
