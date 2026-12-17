module

public import PathPrinting.InspectReady

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Gauge
open Kruskal SimpleGraph Paid

variable {V : Type} [DecidableEq V] {T D : SimpleGraph V} {a b x : V}
    {g : Gauge V} {p : T.Walk a b} {j f : ℕ} {w ρ : ℕ → V → ℝ}

omit [DecidableEq V] in
theorem due_le_left (hw : ∀ i v, 0 ≤ w i v) (x : V) (f : ℕ) :
    g.due w j p ≤ w j x+g.left w j x f p := by
  have := hw j x
  exact le_add_of_nonneg_of_le this (le_add_of_nonneg_left (by positivity))

variable [Fintype V] {ht : T ≤ D} {P : Sym2 V → Prop}
    {down : V → V → Paid (Reply V)}

/-- x is the start of the entire piece and stays fixed as a charge
index when the remainder starts farther and farther to the right. -/
theorem row_meets (hc : Monotone g.cut) (hw : ∀ i v, 0 ≤ w i v) (hd : ∀ i v, 0 ≤ ρ i v)
    (hp : p.IsPath) (hb : high g.key (g.cut j) p ≤ f) (hf : f ≤ g.budget)
    (hs : Pivots g j p (w j x) (ρ j x)) (hq : Probes g D j p (w j x) (ρ j x))
    (hP : ∀ e, Loose D p e → P e) (hL : Lower g ht P j down p w ρ) (t : ℕ) :
    Meets (g.row down j f a b t) (Report ht P p t)
      (g.left w j x f p) (g.left ρ j x f p) := by
  have ha := hw j x
  have hδ := hd j x
  induction f generalizing a b t with
  | zero =>
    simpa only [row,left,Nat.cast_zero,zero_mul,zero_add] using
      hL.whole (no_high (Nat.eq_zero_of_le_zero hb)) t
  | succ f ih =>
    rw [row,left_succ,left_succ]
    apply (hs.locate ha hδ hp (hb.trans hf)).seq (add_nonneg hδ (left_nonneg hd _ _ _ _ _))
    rintro (_|⟨u,v⟩) he
    · exact (hL.whole he t).weaken (fun _ z => z) (due_le_left hw x f) (due_le_left hd x f)
    obtain ⟨l,h,r,he,hk,hl⟩ := he
    obtain ⟨hleft,hright⟩ := first_parts he
    obtain ⟨L,hlen,hprobe⟩ := hq.at_cut hp he
    apply hprobe.seq (left_nonneg hd _ _ _ _ _)
    rintro (_|_) hy
    · rw [ite_eq_right Bool.false_ne_true,left_split hc he hk,left_split hc he hk]
      refine (hL l hleft hl).seq (left_nonneg hd g j x f r) ?_
      rintro (e|i) hi
      · exact ret_meets hi (left_nonneg hw _ _ _ _ _) (left_nonneg hd _ _ _ _ _)
      · obtain ⟨z,hi,heq⟩ := hi
        rw [zero_add] at heq
        subst z
        have hr := Walk.isPath_of_isSubwalk hright hp
        have hhigh := high_right he hp hk
        exact (ih hr (by omega) (by omega) (hs.sub hright) (hq.sub hright)
          (fun e he => hP _ (he.sub hright)) (hL.sub hright) (t+i+1)).weaken
          (fun _ z => Report.join he hlen hy hi z) le_rfl le_rfl
    · rw [ite_eq_left rfl]
      exact ret_meets (hP _ (loose_of_test ht hp he hlen hy))
        (left_nonneg hw _ _ _ _ _) (left_nonneg hd _ _ _ _ _)

end PathPrinting.Blocks.Inspection.Gauge
