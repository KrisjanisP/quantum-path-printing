module

public import PathPrinting.PortalLoop
public import PathPrinting.PortalCodec

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Finset Paid

/-- Only portals can have nonblank labels, and every score fits the table cap. -/
def SmallTable {V X : Type} (a : V) (H : ℕ) (Z : Finset V) (t : Table V X) :=
  (∀ v ∉ Z, t v = blank a H) ∧ (∀ v, (t v).score ≤ H+1)

variable {V X : Type} {a u v : V} {H k : ℕ} {Z : Finset V} {t r : Table V X}

theorem start_small [DecidableEq V] (ha : a ∈ Z) :
    SmallTable a H Z (start a H : Table V X) := by
  constructor
  · intro x hx
    have hne : x ≠ a := fun he => hx (he.symm ▸ ha)
    simp [start,hne]
  · intro x
    unfold start
    split <;> simp [blank]

theorem SmallTable.offer [DecidableEq V] (h : SmallTable a H Z t) (hv : v ∈ Z)
    (u : V) (j : ℕ) (z : Option X) : SmallTable a H Z (Portal.offer t u v j z) := by
  refine ⟨?_,fun x => (offer_mono t u v j z x).trans (h.2 x)⟩
  intro x hx
  have hne : x ≠ v := fun he => hx (he.symm ▸ hv)
  unfold Portal.offer
  split
  · rw [Function.update_of_ne hne]
    exact h.1 x hx
  · exact h.1 x hx

private theorem ret_done_eq (h : (.done r,k) ∈ (ret (.done t : Outcome V X)).support) :
    r = t := by
  simp [ret] at h
  exact h.1

/-- Aborts and removals are terminal, so a supported completion has a completed prefix. -/
theorem next_done_support {p : Paid (Outcome V X)} {f : Table V X → Paid (Outcome V X)}
    (h : (.done r,k) ∈ (p.seq (next f)).support) :
    ∃ s i j, (.done s,i) ∈ p.support ∧ (.done r,j) ∈ (f s).support := by
  obtain ⟨⟨o,i⟩,ho,hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨⟨y,j⟩,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
  have hy' : y = .done r := congrArg Prod.fst he
  subst y
  cases o with
  | abort => simp [next,ret] at hy
  | remove e => simp [next,ret] at hy
  | done s => exact ⟨s,i,j,ho,hy⟩

theorem move_small [DecidableEq V] (read : Reader V X) (es : List (Sym2 V))
    (h : SmallTable a H Z t) (hv : v ∈ Z)
    (hm : (.done r,k) ∈ (move read es t u v).support) : SmallTable a H Z r := by
  unfold move at hm
  split at hm
  · rw [ret_done_eq hm]
    exact h.offer hv u 1 none
  · obtain ⟨⟨y,j⟩,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    have hy : accept t u v y = .done r := congrArg Prod.fst he
    cases y with
    | abort => simp [accept] at hy
    | remove e => simp [accept] at hy
    | far =>
      rw [← Outcome.done.inj hy]
      exact h
    | save d z =>
      rw [← Outcome.done.inj hy]
      exact h.offer hv u d (some z)

theorem row_small [DecidableEq V] (read : Reader V X) (es : List (Sym2 V)) (u : V)
    (vs : List V) (h : SmallTable a H Z t) (hv : ∀ v ∈ vs, v ∈ Z)
    (hr : (.done r,k) ∈ (row read es u vs t).support) : SmallTable a H Z r := by
  induction vs generalizing t k with
  | nil =>
    rw [row] at hr
    rw [ret_done_eq hr]
    exact h
  | cons v vs ih =>
    rw [row] at hr
    obtain ⟨s,i,j,hm,hs⟩ := next_done_support hr
    exact ih (move_small read es h (hv v List.mem_cons_self) hm)
      (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hs

theorem rounds_small [LinearOrder V] (read : Reader V X) (a b : V) (es : List (Sym2 V))
    (n : ℕ) {W : Finset V} (h : SmallTable a H (points a b es) t)
    (hr : (.done r,k) ∈ (rounds read a b es n W t).support) :
    SmallTable a H (points a b es) r := by
  induction n generalizing W t k with
  | zero => simp [rounds,ret] at hr
  | succ n ih =>
    rw [rounds] at hr
    split at hr
    · rw [ret_done_eq hr]
      exact h
    · obtain ⟨s,i,j,hm,hs⟩ := next_done_support hr
      exact ih (row_small read es _ _ h (fun _ hx => (in_queue.mp hx).1) hm) hs

/-- Even incorrect inspection replies preserve the table bounds on a completed pass. -/
theorem pass_small [LinearOrder V] (read : Reader V X) (a b : V) (es : List (Sym2 V))
    (H : ℕ) {t : Table V X} {k : ℕ}
    (ht : (.done t,k) ∈ (pass read a b es H).support) : SmallTable a H (points a b es) t :=
  rounds_small read a b es _ (start_small (mem_points.mpr (.inl rfl))) ht

end PathPrinting.Blocks.Portal
