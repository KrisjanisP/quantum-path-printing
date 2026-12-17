module

public import PathPrinting.PortalLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset

variable {V X : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b u v : V} {es : List (Sym2 V)} {H : ℕ} {W : Finset V}
    {t r : Table V X} {R : Replay V X}

/-- Strict improvements replace a label and its sole witness together. -/
def offer (t : Table V X) (u v : V) (j : ℕ) (z : Option X) : Table V X :=
  let d := (t u).score+j
  if d < (t v).score then Function.update t v ⟨d,u,z⟩ else t

theorem offer_le (t : Table V X) (u v : V) (j : ℕ) (z : Option X) :
    (offer t u v j z v).score ≤ (t u).score+j := by
  unfold offer
  split
  · rw [Function.update_self]
  · exact le_of_not_gt (by assumption)

theorem offer_mono (t : Table V X) (u v : V) (j : ℕ) (z : Option X) (x : V) :
    (offer t u v j z x).score ≤ (t x).score := by
  unfold offer
  split
  · rename_i h
    by_cases h' : x = v
    · subst x
      rw [Function.update_self]
      exact h.le
    · rw [Function.update_of_ne h']
  · exact le_rfl

variable {Z : Finset V}

theorem Safe.offer (h : Safe G a H Z W R t) (hu : u ∈ W) (hv : v ∈ Z) (hn : v ∉ W)
    {z : Option X} (q : G.Walk u v) (hr : Leg R u v z q.support.tail) :
    Safe G a H Z W R (Portal.offer t u v q.length z) := by
  have hne : u ≠ v := fun he => hn (he ▸ hu)
  have hp : 0 < q.length := Nat.pos_of_ne_zero (fun he => hne (Walk.eq_of_length_eq_zero he))
  obtain ⟨_,hk,hd⟩ := h.settled _ hu
  obtain ⟨ha,_⟩ := h.sound u hk
  dsimp only [Portal.offer]
  split
  · rename_i hl
    have hna : a ≠ v := by
      rintro rfl
      rw [h.source] at hl
      omega
    refine ⟨by rw [Function.update_of_ne hna,h.source],?_,?_,?_,?_,?_⟩
    · intro x hx
      by_cases he : x = v
      · subst x
        rw [Function.update_self]
        exact ⟨ha.trans q.reachable,(ha.dist_triangle_left v).trans
          (Nat.add_le_add hd.ge (dist_le q))⟩
      · rw [Function.update_of_ne he] at hx ⊢
        exact h.sound _ hx
    · intro x hxa hx
      by_cases he : x = v
      · subst x
        rw [Function.update_self]
        simp only [Function.update_of_ne hne]
        exact ⟨hu,by omega,q,rfl,hr⟩
      · rw [Function.update_of_ne he] at hx ⊢
        have hprev := h.prior _ hxa hx
        have he' : (t x).prev ≠ v := fun eq => hn (eq ▸ hprev.1)
        rw [Function.update_of_ne he']
        exact hprev
    · intro x hx
      rw [Function.update_of_ne (show x ≠ v from fun eq => hn (eq ▸ hx))]
      exact h.settled _ hx
    · intro x hx
      rw [Function.update_of_ne (show x ≠ v from fun eq => hx (eq.symm ▸ hv))]
      exact h.spare _ hx
    · intro x
      by_cases he : x = v
      · subst x
        rw [Function.update_self]
        exact hl.le.trans (h.bound v)
      · rw [Function.update_of_ne he]
        exact h.bound _
  · exact h

omit [DecidableEq V] in
theorem PaidUp.mono (h : PaidUp G a es H u v t) (hm : ∀ x, (r x).score ≤ (t x).score) :
    PaidUp G a es H u v r :=
  fun _ hj hl => (hm _).trans (h _ hj hl)

/-- A completed row must preserve earlier relaxations and the
settled set; a discovered nonbridge discards the entire row. -/
def Change (G : SimpleGraph V) (a b : V) (es : List (Sym2 V)) (H : ℕ) (W : Finset V)
    (R : Replay V X) (u : V) (vs : List V) (t r : Table V X) : Prop :=
  Safe G a H (points a b es) W R r ∧ (∀ x, (r x).score ≤ (t x).score) ∧
    ∀ v ∈ vs, PaidUp G a es H u v r

theorem Change.cons {l : List V} {t' : Table V X}
    (h : Change G a b es H W R u [v] t t') (h' : Change G a b es H W R u l t' r) :
    Change G a b es H W R u (v :: l) t r := by
  refine ⟨h'.1,fun x => (h'.2.1 x).trans (h.2.1 x),?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact (h.2.2 _ (by simp)).mono h'.2.1
  · exact h'.2.2 _ hy

end PathPrinting.Blocks.Portal
