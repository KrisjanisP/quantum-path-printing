module

public import PathPrinting.PortalLast

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset

structure Tag (V X : Type) where
  score : ℕ
  prev : V
  seed : Option X

abbrev Table (V X : Type) := V → Tag V X

variable {V X : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b u v : V} {es : List (Sym2 V)} {H : ℕ} {W : Finset V}
    {t : Table V X}

/-- R specifies how to replay one saved leg. The empty seed denotes
a single explicit edge and the resulting one-vertex write. -/
abbrev Replay (V X : Type) := V → V → X → List V → Prop

def Leg (R : Replay V X) (u v : V) (seed : Option X) (xs : List V) : Prop :=
  match seed with
  | none => xs = [v]
  | some z => R u v z xs

def blank (a : V) (H : ℕ) : Tag V X := ⟨H+1,a,none⟩

def start (a : V) (H : ℕ) : Table V X :=
  fun v => if v = a then ⟨0,a,none⟩ else blank a H

variable {R : Replay V X}

/-- Only labels at most H are live. All back-pointers go to settled
portals at strictly smaller labels. Proof witnesses are not stored. -/
structure Safe (G : SimpleGraph V) (a : V) (H : ℕ) (Z W : Finset V)
    (R : Replay V X) (t : Table V X) : Prop where
  source : (t a).score = 0
  sound : ∀ v, (t v).score ≤ H → G.Reachable a v ∧ G.dist a v ≤ (t v).score
  prior : ∀ v, v ≠ a → (t v).score ≤ H →
    (t v).prev ∈ W ∧ (t (t v).prev).score < (t v).score ∧
      ∃ q : G.Walk (t v).prev v, (t v).score = (t (t v).prev).score + q.length ∧
        Leg R (t v).prev v (t v).seed q.support.tail
  settled : ∀ u ∈ W, u ∈ Z ∧ (t u).score ≤ H ∧ (t u).score = G.dist a u
  spare : ∀ v ∉ Z, t v = blank a H
  bound : ∀ v, (t v).score ≤ H+1

/-- The minimum needs all legs with total length at most H. A pair
may be omitted whenever no such leg can use it. -/
def PaidUp (G : SimpleGraph V) (a : V) (es : List (Sym2 V)) (H : ℕ) (u v : V)
    (t : Table V X) : Prop :=
  ∀ j, (s(u,v) ∈ es ∧ j = 1 ∨ ∃ q : (sub G es).Walk u v, j = q.length) →
    G.dist a u + j ≤ H → (t v).score ≤ G.dist a u + j

structure Ready (G : SimpleGraph V) (a b : V) (es : List (Sym2 V)) (H : ℕ) (W : Finset V)
    (R : Replay V X) (t : Table V X) : Prop extends Safe G a H (points a b es) W R t where
  paid : ∀ u ∈ W, ∀ v ∈ points a b es, v ∉ W → PaidUp G a es H u v t

theorem initial (G : SimpleGraph V) (a b : V) (es : List (Sym2 V)) (H : ℕ) (R : Replay V X) :
    Ready G a b es H ∅ R (start a H) := by
  refine ⟨⟨by simp [start],?_,?_,by simp,?_,?_⟩,by simp⟩
  · intro v hv
    by_cases h : v = a
    · subst v
      exact ⟨Reachable.rfl,by simp⟩
    · simp [start,h,blank] at hv
  · intro v hn hv
    simp [start,hn,blank] at hv
  · intro v hv
    exact ite_eq_right (fun h => hv (mem_points.mpr (.inl h)))
  · intro v
    unfold start
    split <;> simp [blank]

def Cheapest (Z W : Finset V) (t : Table V X) (x : V) :=
  x ∈ Z ∧ x ∉ W ∧ ∀ v ∈ Z, v ∉ W → (t x).score ≤ (t v).score

/-- Follow progressively shorter last legs until the induction
encounters the initial label or a previously settled portal. -/
theorem Ready.minimal {x : V} (h : Ready G a b es H W R t)
    (hx : Cheapest (points a b es) W t x)
    (hv : v ∈ points a b es) (hn : v ∉ W) (hr : G.Reachable a v) (hd : G.dist a v ≤ H) :
    (t x).score ≤ G.dist a v := by
  induction v using WellFounded.induction (measure (G.dist a)).wf with
  | h v ih =>
    by_cases ha : v = a
    · subst v
      exact (hx.2.2 _ hv hn).trans (h.source ▸ Nat.zero_le _)
    obtain ⟨u,hu,hr',hd',hl⟩ := last_leg (es := es) (b := b) ha hr
    by_cases hw : u ∈ W
    · have hleg := h.paid u hw v hv hn
      rcases hl with ⟨he,hdv⟩|⟨q,hdv⟩
      · rw [hdv] at hd ⊢
        exact (hx.2.2 _ hv hn).trans (hleg _ (.inl ⟨he,rfl⟩) hd)
      · rw [hdv] at hd ⊢
        exact (hx.2.2 _ hv hn).trans (hleg _ (.inr ⟨q,rfl⟩) hd)
    · exact (ih u hd' hu hw hr' (hd'.le.trans hd)).trans hd'.le

theorem Ready.settle {x : V} (h : Ready G a b es H W R t)
    (hx : Cheapest (points a b es) W t x) (hb : b ∉ W) (hd : Near G a b H) :
    Safe G a H (points a b es) (insert x W) R t := by
  obtain ⟨p,hp⟩ := hd
  have hl := (dist_le p).trans hp
  have hk := (h.minimal hx (mem_points.mpr (.inr (.inl rfl))) hb p.reachable hl).trans hl
  obtain ⟨hr,hs⟩ := h.sound x hk
  have he := le_antisymm (h.minimal hx hx.1 hx.2.1 hr (hs.trans hk)) hs
  refine ⟨h.source,h.sound,?_,?_,h.spare,h.bound⟩
  · intro v hn hv
    obtain ⟨hw,hq⟩ := h.prior v hn hv
    exact ⟨mem_insert_of_mem hw,hq⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hw
    · exact ⟨hx.1,hk,he⟩
    · exact h.settled v hw

end PathPrinting.Blocks.Portal
