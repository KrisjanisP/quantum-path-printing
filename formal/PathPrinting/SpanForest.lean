module

public import PathPrinting.SpanTree

@[expose] public section
namespace PathPrinting.Hidden.Span
open Rail Parity

variable {r u n : ℕ}

private def side : Point r u n → Bool
  | .inl (s,_) => s
  | .inr _ => false

private def height : Point r u n → ℕ
  | .inl (_,i) => i.val
  | .inr (.inl j) => 2+j.val
  | .inr (.inr _) => 0

/-- The parent direction at a heap root is free for the extension. -/
private def back : Point r u n → Point r u n
  | .inl (s,i) =>
    if h : i.val = 1 ∧ s = false ∧ 0 < u then tail ⟨0,h.2.2⟩
    else hub s ⟨i.val/2,by have := i.isLt; omega⟩
  | .inr (.inl j) =>
    if h : j.val = 0 ∧ 0 < r then root h.2 false
    else tail ⟨j.val-1,by have := j.isLt; omega⟩
  | .inr (.inr j) => .inr (.inr j)

private theorem cross_link {x : Pair r} {v w : Point r u n} (h : Link x v w) :
    side v ≠ side w → v = hub false (leaf x.1) ∧ w = hub true (leaf x.2) := by
  cases h <;> simp [side, hub, root, tail]

private theorem rising_link {x : Pair r} {v w : Point r u n} (h : Link x v w) :
    side v = side w → height v < height w ∧ back w = v := by
  cases h with
  | fork s i j hj he =>
    have hn : j.val ≠ 1 := by omega
    simp [height, back, hub, hn, he]
    omega
  | bridge => simp [side, hub]
  | base hr hu => simp [height, back, root, hub, tail, hr]
  | step i j he =>
    have hn : j.val ≠ 0 := by omega
    simp [height, back, tail, hn, Fin.ext_iff]
    omega

private theorem lower {x : Pair r} {v w : Point r u n} (h : (graph x).Adj v w)
    (hs : side v = side w) (hl : height w < height v) : back v = w := by
  rcases adj.mp h with h | h
  · exact (Nat.not_lt_of_ge hl.le (rising_link h hs).1).elim
  · exact (rising_link h hs.symm).2

/-- The extension stays on the left side; the only cross edge is the bridge. -/
theorem acyclic (x : Pair r) : (graph (u:=u) (n:=n) x).IsAcyclic := by
  apply Rail.bridge_forest _ height side (hub false (leaf x.1)) (hub true (leaf x.2))
  · simp [side, hub]
  · intro v w h hs
    rcases adj.mp h with h | h
    · exact Or.inl (cross_link h hs)
    · exact Or.inr (cross_link h hs.symm).symm
  · intro v w h hs
    rcases adj.mp h with h | h
    · exact (rising_link h hs).1.ne
    · exact (rising_link h hs.symm).1.ne.symm
  · intro v w z hw hz sw sz lw lz
    exact (lower hw sw lw).symm.trans (lower hz sz lz)

/-- On the bridge endpoints the left-child direction points across instead. -/
private def forward (x : Pair r) (d : Bool) : Point r u n → Point r u n
  | v@(.inl (s,i)) =>
    if h : 2*i.val+d.toNat < 4*r then hub s ⟨_,h⟩
    else if d then v else hub (!s) (leaf (if s then x.1 else x.2))
  | v@(.inr (.inl j)) =>
    if h : j.val+1 < u ∧ d = false then tail ⟨_,h.1⟩ else v
  | v@(.inr (.inr _)) => v

private def atDir (x : Pair r) (v : Point r u n) : Option Bool → Point r u n
  | none => back v
  | some d => forward x d v

private theorem link_dirs {x : Pair r} {v w : Point r u n} (h : Link x v w) :
    ∃ d e, atDir x v d = w ∧ atDir x w e = v := by
  cases h with
  | fork s i j hj he =>
    let d := if j.val % 2 = 0 then false else true
    have hd : j.val = 2*i.val+d.toNat := by
      dsimp [d]
      split <;> simp <;> omega
    have hb : 2*i.val+d.toNat < 4*r := hd ▸ j.isLt
    refine ⟨some d, none, ?_, (rising_link (Link.fork (x := x) s i j hj he) rfl).2⟩
    simp [atDir, forward, hub, hb, Fin.ext_iff, hd]
  | bridge =>
    have hl (w : Row r) : ¬ 2*(leaf w).val < 4*r := by
      have := leaf_range w
      omega
    exact ⟨some false, some false, by simp [atDir, forward, hub, hl],
      by simp [atDir, forward, hub, hl]⟩
  | base hr hu =>
    exact ⟨none, none, by simp [atDir, back, root, hub, hu],
      (rising_link (Link.base (x := x) hr hu) rfl).2⟩
  | step i j he =>
    have hb : i.val+1 < u := by have := j.isLt; omega
    exact ⟨some false, none, by simp [atDir, forward, tail, hb, Fin.ext_iff, he],
      (rising_link (Link.step (x := x) i j he) rfl).2⟩

theorem degree_le (x : Pair r) (v : Point r u n) : Forest.ports (graph x) v ≤ 3 := by
  classical
  rw [Forest.ports_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  have present (w : (graph x).neighborSet v) : ∃ d, atDir x v d = w.val := by
    rcases adj.mp w.property with h | h
    · obtain ⟨d,_,hd,_⟩ := link_dirs h
      exact ⟨d,hd⟩
    · obtain ⟨_,d,_,hd⟩ := link_dirs h
      exact ⟨d,hd⟩
  let tag (w : (graph x).neighborSet v) := Classical.choose (present w)
  have recover (w : (graph x).neighborSet v) : atDir x v (tag w) = w.val :=
    Classical.choose_spec (present w)
  have inj : Function.Injective tag := fun a b h =>
    Subtype.ext ((recover a).symm.trans ((congrArg (atDir x v) h).trans (recover b)))
  simpa using Fintype.card_le_of_injective tag inj

end PathPrinting.Hidden.Span
