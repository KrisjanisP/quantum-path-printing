module

public import PathPrinting.InspectStep
public import PathPrinting.BondRank

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y u v : V}

/-- The count of the edges certified by a recursive sequence of negative tests. -/
inductive Counted (D : SimpleGraph V) : {x y : V} → D.Walk x y → ℕ → Prop
  | nil {x : V} : Counted D (Walk.nil : D.Walk x x) 0
  | step {x y u v : V} (l : D.Walk x u) (he : D.Adj u v) (r : D.Walk v y)
      {L : ℝ} {i j : ℕ} (hL : ((l.append (r.cons he)).length : ℝ) ≤ L)
      (ht : Test (D.deleteEdges {s(u,v)}) x y (4 * L) false)
      (hl : Counted D l i) (hr : Counted D r j) :
      Counted D (l.append (r.cons he)) (i + 1 + j)

theorem Counted.exact {p : D.Walk x y} {n : ℕ} (h : Counted D p n) (hp : p.IsPath) :
    n = p.length ∧ p.length = D.dist x y := by
  induction h with
  | nil => simp
  | step l he r hL ht _ _ ihl ihr =>
    obtain ⟨hil, hdl⟩ := ihl hp.of_append_left
    obtain ⟨hir, hdr⟩ := ihr hp.of_append_right.of_cons
    have hle := dist_le (l.append (r.cons he))
    obtain ⟨q, hq⟩ := (l.append (r.cons he)).reachable.exists_walk_length_eq_dist
    obtain ⟨l', r', hsplit⟩ := (inspect_step l he r hp hL ht).2 rfl q hq
    have hleft := hdl.trans_le (dist_le l')
    have hright := hdr.trans_le (dist_le r')
    rw [hsplit, Walk.length_append, Walk.length_cons] at hq
    simp only [Walk.length_append, Walk.length_cons] at hle ⊢
    omega

theorem inspect_restart {S : Set V} {w : ℕ} {es : List (Sym2 V)}
    (hw : Bounded (core G s t) w) (hs : Block (core G s t) S) (hpeel : Peel G S es)
    (hD : D = G.deleteEdges {f | f ∈ es}) (hx : x ∈ S) (hy : y ∈ S)
    (l : D.Walk x u) (he : D.Adj u v) (r : D.Walk v y)
    {L : ℝ} (hp : (l.append (r.cons he)).IsPath)
    (hL : ((l.append (r.cons he)).length : ℝ) ≤ L)
    (ht : Test (D.deleteEdges {s(u,v)}) x y (4 * L) true) :
    Peel G S (s(u,v) :: es) ∧ es.length < w := by
  subst D
  have hstay := hs.stays (G.deleteEdges_le _) hx hy hp
  have hu := hstay u ((Walk.mem_support_append_iff _ _).2 (.inl l.end_mem_support))
  have hv := hstay v ((Walk.mem_support_append_iff _ _).2 (.inr (by
    rw [Walk.support_cons, List.mem_cons]
    exact Or.inr r.start_mem_support)))
  have hr := (inspect_step l he r hp hL ht).1 rfl
  have hnext := Peel.cons hpeel he hu hv hr
  have hbound := hw.restarts hs hnext
  exact ⟨hnext, Nat.lt_of_succ_le hbound⟩

end PathPrinting.Blocks
