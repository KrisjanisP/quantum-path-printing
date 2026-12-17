module

public import PathPrinting.PortalStep

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset Inspection Paid

variable {V X : Type} {G : SimpleGraph V} {a b u v : V} {es : List (Sym2 V)}
    {H : ℕ} {W : Finset V} {t : Table V X} {R : Replay V X} {E : Sym2 V → Prop}

inductive Outcome (V X : Type)
  | abort
  | remove (edge : Sym2 V)
  | done (t : Table V X)

def Result (E : Sym2 V → Prop) (Q : Table V X → Prop) : Outcome V X → Prop
  | .abort => False
  | .remove e => E e
  | .done t => Q t

abbrev Reader (V X : Type) := V → V → Paid (Answer V X)

def Correct (G : SimpleGraph V) (es : List (Sym2 V)) (H : ℕ) (R : Replay V X)
    (E : Sym2 V → Prop) (u v : V) : Answer V X → Prop
  | .abort => False
  | .remove e => E e
  | .far => ¬ Near (sub G es) u v H
  | .save i z => ∃ q : (sub G es).Walk u v, i = q.length ∧
      q.length = (sub G es).dist u v ∧ R u v z q.support.tail

variable [DecidableEq V]

def accept (t : Table V X) (u v : V) : Answer V X → Outcome V X
  | .abort => .abort
  | .remove e => .remove e
  | .far => .done t
  | .save j z => .done (offer t u v j (some z))

/-- Explicit edges always win against a detour between their
endpoints. No inspection or random bits are needed there. -/
def move (read : Reader V X) (es : List (Sym2 V)) (t : Table V X) (u v : V) :
    Paid (Outcome V X) :=
  if s(u,v) ∈ es then ret (.done (offer t u v 1 none))
  else (read u v).send (accept t u v)

theorem explicit (h : Safe G a H (points a b es) W R t) (hu : u ∈ W)
    (hv : v ∈ points a b es) (hn : v ∉ W) (he : G.Adj u v) :
    Change G a b es H W R u [v] t (offer t u v 1 none) := by
  refine ⟨h.offer hu hv hn he.toWalk rfl,offer_mono _ _ _ _ _,?_⟩
  intro x hx j hj _
  obtain rfl := List.mem_singleton.mp hx
  have hl : 1 ≤ j := by
    rcases hj with ⟨_,rfl⟩|⟨q,rfl⟩
    · exact le_rfl
    · exact Nat.pos_of_ne_zero (fun hz => he.ne (Walk.eq_of_length_eq_zero hz))
  apply (offer_le t u _ _ _).trans
  rw [(h.settled _ hu).2.2]
  exact Nat.add_le_add_left hl _

theorem read_change (h : Safe G a H (points a b es) W R t) (hu : u ∈ W)
    (hv : v ∈ points a b es) (hn : v ∉ W) (he : s(u,v) ∉ es) (y : Answer V X)
    (hy : Correct G es H R E u v y) :
    Result E (Change G a b es H W R u [v] t) (accept t u v y) := by
  rcases y with _|_|e|⟨j,z⟩
  · exact hy.elim
  · refine ⟨h,fun _ => le_rfl,?_⟩
    intro x hx k hk hl
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨q,rfl⟩ := hk.resolve_left (fun h => he h.1)
    exact (hy ⟨q,by omega⟩).elim
  · exact hy
  · obtain ⟨q,rfl,hq,hr⟩ := hy
    have hd : sub G es ≤ G := G.deleteEdges_le _
    have hleg : Leg R u v (some z) (q.mapLe hd).support.tail := by
      rw [Walk.support_mapLe_eq_support]
      exact hr
    have hs := h.offer hu hv hn (q.mapLe hd) hleg
    rw [Walk.length_mapLe] at hs
    refine ⟨hs,offer_mono _ _ _ _ _,?_⟩
    intro x hx k hk _
    obtain rfl := List.mem_singleton.mp hx
    obtain ⟨q',rfl⟩ := hk.resolve_left (fun h => he h.1)
    apply (offer_le _ _ _ _ _).trans
    rw [(h.settled _ hu).2.2,hq]
    exact Nat.add_le_add_left (dist_le q') _

variable {read : Reader V X} {A δ : ℝ}

structure Service (G : SimpleGraph V) (a b : V) (es : List (Sym2 V)) (H : ℕ)
    (R : Replay V X) (E : Sym2 V → Prop) (read : Reader V X) (A δ : ℝ) : Prop where
  cost : 0 ≤ A
  risk : 0 ≤ δ
  edges : ∀ u v, s(u,v) ∈ es → G.Adj u v
  call : ∀ u ∈ points a b es, ∀ v ∈ points a b es, u ≠ v →
    Meets (read u v) (Correct G es H R E u v) A δ

theorem Service.move_meets (hs : Service G a b es H R E read A δ)
    (h : Safe G a H (points a b es) W R t) (hu : u ∈ W)
    (hv : v ∈ points a b es) (hn : v ∉ W) :
    Meets (move read es t u v) (Result E (Change G a b es H W R u [v] t)) A δ := by
  unfold move
  split
  · rename_i he
    exact ret_meets (explicit h hu hv hn (hs.edges _ _ he)) hs.cost hs.risk
  · rename_i he
    exact (hs.call u (h.settled u hu).1 v hv (fun eq => hn (eq ▸ hu))).send
      (read_change h hu hv hn he)

end PathPrinting.Blocks.Portal
