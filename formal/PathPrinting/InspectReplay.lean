module

public import PathPrinting.InspectEmit

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Gauge
open SimpleGraph Paid PathPrinting.Blocks.Inspection.Task
variable {V : Type} [DecidableEq V] {T : SimpleGraph V} {a b x u v : V}
    {g : Gauge V} {p : T.Walk a b} {j f : ℕ} {w ρ : ℕ → V → ℝ}

/-- Time for the silent descents and writes is tracked in ticks,
independently of the walk-probe ledger. -/
def span (B n l : ℕ) := (n*(2*B+1)+1)*(l+1)

def portion (B j f l : ℕ) := span B j l + 2*f+1

def Subplays (g : Gauge V) (j : ℕ) (p : T.Walk a b) (w ρ : ℕ → V → ℝ) :=
  ∀ ⦃u v⦄ (q : T.Walk u v), q.IsSubwalk p → (∀ e ∈ q.edges, g.key e < g.cut j) →
    Plays g.replay [g.beginAt j u v] q.support.tail (span g.budget j q.length)
      (g.due w j q) (g.due ρ j q)

theorem Subplays.sub (h : Subplays g j p w ρ) {q : T.Walk u v} (hq : q.IsSubwalk p) :
    Subplays g j q w ρ := fun _ _ z hz => h z (hz.trans hq)

private theorem join {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    (hc : Monotone g.cut) (hw : ∀ i v, 0 ≤ w i v) (hd : ∀ i v, 0 ≤ ρ i v)
    (hp : p = l.append (r.cons he)) (hk : g.cut j ≤ g.key s(u,v))
    (hl : Plays g.replay [g.beginAt j a u] l.support.tail (span g.budget j l.length)
      (g.due w j l) (g.due ρ j l))
    (hr : Plays g.replay [piece (j+1) f v b] r.support.tail (portion g.budget j f r.length)
      (g.left w j x f r) (g.left ρ j x f r)) :
    Plays g.replay (g.resume j f a b [] (some (u,v))) p.support.tail
      (portion g.budget j f p.length + 1)
      (w j x+g.left w j x f p) (ρ j x+g.left ρ j x f p) := by
  have emit : Plays g.replay [write v] [v] 1 0 0 := Plays.write fun _ => rfl
  have h := (hl.append emit le_rfl).append hr (left_nonneg hd _ _ _ _ _)
  have heq : p.support.tail = l.support.tail ++ [v] ++ r.support.tail := by
    rw [hp,Walk.tail_support_append,Walk.support_cons,List.tail_cons,List.append_assoc,
      List.singleton_append,Walk.cons_tail_support]
  rw [heq,left_split hc hp hk,left_split hc hp hk]
  simp only [add_zero] at h
  refine h.weaken ?_ (le_add_of_nonneg_left (hw _ _)) (le_add_of_nonneg_left (hd _ _))
  simp only [hp,Walk.length_append,Walk.length_cons,portion,span]
  exact le_of_eq (by ring)

theorem play_row (hc : Monotone g.cut) (hw : ∀ i v, 0 ≤ w i v) (hd : ∀ i v, 0 ≤ ρ i v)
    (hp : p.IsPath) (hb : high g.key (g.cut j) p ≤ f) (hf : f ≤ g.budget)
    (hs : Pivots g j p (w j x) (ρ j x)) (hL : Subplays g j p w ρ) :
    Plays g.replay [piece (j+1) f a b] p.support.tail (portion g.budget j f p.length)
      (g.left w j x f p) (g.left ρ j x f p) := by
  have ha := hw j x
  have hδ := hd j x
  induction f generalizing a b with
  | zero =>
    have h := hL p p.isSubwalk_rfl (no_high (Nat.eq_zero_of_le_zero hb))
    simp only [portion,left,Nat.cast_zero,zero_mul,mul_zero,zero_add,add_zero]
    exact h.silent (fun _ => rfl)
  | succ f ih =>
    have hk : portion g.budget j (f+1) p.length = (portion g.budget j f p.length+1)+1 := by
      unfold portion
      omega
    rw [hk,left_succ,left_succ]
    refine Plays.ask (g.resume j f a b []) ?_ (hs.locate ha hδ hp (hb.trans hf))
      (add_nonneg hδ (left_nonneg hd _ _ _ _ _)) ?_
    · intro s
      rw [replay]
      congr 1
      funext e
      cases e <;> rfl
    rintro (_|⟨u,v⟩) he
    · exact (hL p p.isSubwalk_rfl he).weaken (by unfold portion; omega)
        (due_le_left hw x f) (due_le_left hd x f)
    obtain ⟨l,h,r,he,hk,hl⟩ := he
    obtain ⟨hleft,hright⟩ := first_parts he
    have hr := Walk.isPath_of_isSubwalk hright hp
    have hhigh := high_right he hp hk
    exact join hc hw hd he hk (hL l hleft hl)
      (ih hr (by omega) (by omega) (hs.sub hright) (hL.sub hright))

end PathPrinting.Blocks.Inspection.Gauge
