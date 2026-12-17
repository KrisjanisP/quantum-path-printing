module

public import PathPrinting.KruskalDescent

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid
variable {V : Type} {D : SimpleGraph V} {key : Sym2 V → ℕ} {a b u v : V}
    {p : D.Walk a b} {n : ℕ} {T δ S ε : ℝ} {step : V → V → Paid (V × V)}
    {label : V → Paid Bool} {P : V → Bool → Prop}

/-- Use the already known label when a split side is empty. Fresh
labels at the same vertex need not agree in the tolerance gap. -/
def keep [DecidableEq V] (label : V → Paid Bool) (a : V) (b : Bool) (u : V) :
    Paid Bool := if a = u then ret b else label u

theorem keep_meets [DecidableEq V] {i : Bool} (hs : 0 ≤ S) (he : 0 ≤ ε)
    (ha : P a i) (hu : Meets (label u) (P u) S ε) :
    Meets (keep label a i u) (fun z => P u z ∧ (a = u → z = i)) S ε := by
  unfold keep
  split
  · rename_i h
    exact ret_meets ⟨h ▸ ha,fun _ => rfl⟩ hs he
  · rename_i h
    exact hu.weaken (fun _ hz => ⟨hz,fun e => (h e).elim⟩) le_rfl le_rfl

/-- Only the surviving pair is passed to the next round. -/
def findStep [DecidableEq V] (step : V → V → Paid (V × V)) (label : V → Paid Bool) :
    ℕ → V → V → Paid (V × V)
  | 0, a, b => ret (a,b)
  | n+1, a, b => (step a b).seq fun e =>
      (keep label a true e.1).seq fun i =>
        (keep label b false e.2).seq fun j =>
          if i then
            if j then findStep step label n e.2 b else ret e
          else findStep step label n a e.1

def Jump (P : V → Bool → Prop) (p : D.Walk a b) (e : V × V) : Prop :=
  P e.1 true ∧ P e.2 false ∧ ∃ h : D.Adj e.1 e.2, (Walk.cons h .nil).IsSubwalk p

theorem Jump.lift {q : D.Walk u v} {e : V × V} (h : Jump P q e) (hw : q.IsSubwalk p) :
    Jump P p e := by
  obtain ⟨ha,hb,h,hh⟩ := h
  exact ⟨ha,hb,h,hh.trans hw⟩

theorem findStep_meets [DecidableEq V] (ht : 0 ≤ T) (hd : 0 ≤ δ) (hs : 0 ≤ S) (he : 0 ≤ ε)
    (hp : Ready key step T δ n p) (hne : a ≠ b) (ha : P a true) (hb : P b false)
    (hl : ∀ z ∈ p.support, Meets (label z) (P z) S ε) :
    Meets (findStep step label n a b) (Jump P p) (n*(T+2*S)) (n*(δ+2*ε)) := by
  induction n generalizing a b with
  | zero => exact (Nat.not_lt_zero _ (hp.pos hne)).elim
  | succ n ih =>
    have bill (t s : ℝ) : ((n+1:ℕ):ℝ)*(t+2*s) = t+(s+(s+n*(t+2*s))) := by
      push_cast
      ring
    rw [findStep,bill,bill]
    apply (hp.split p p.isSubwalk_rfl hne).seq (by positivity)
    rintro ⟨u,v⟩ hsplit
    obtain ⟨l,h,r,heq,hl',hr',pl,pr⟩ := hp.parts hsplit
    apply (keep_meets hs he ha (hl u (hl'.support_subset l.end_mem_support))).seq (by positivity)
    intro i hi
    apply (keep_meets hs he hb (hl v (hr'.support_subset r.start_mem_support))).seq (by positivity)
    intro j hj
    split
    · rename_i hu
      split
      · rename_i hv
        have hne' : v ≠ b := fun e => by simpa [hv] using hj.2 e.symm
        exact (ih pr hne' (hv ▸ hj.1) hb (fun z hz => hl z (hr'.support_subset hz))).weaken
          (fun _ hz => hz.lift hr') le_rfl le_rfl
      · rename_i hv
        have hj' : j = false := Bool.eq_false_iff.mpr hv
        apply ret_meets _ (by positivity) (by positivity)
        refine ⟨hu ▸ hi.1,hj' ▸ hj.1,h,l,r,?_⟩
        rw [← Walk.concat_eq_append,Walk.concat_append]
        exact heq
    · rename_i hu
      have hi' : i = false := Bool.eq_false_iff.mpr hu
      exact (ih pl (mt hi.2 hu) ha (hi' ▸ hi.1) (fun z hz => hl z (hl'.support_subset hz))).weaken
        (fun _ hz => hz.lift hl') le_rfl le_rfl

theorem findStep_bound [DecidableEq V] {A B : ℕ} (ht : ∀ a b, Bound (step a b) A)
    (hl : ∀ z, Bound (label z) B) (n : ℕ) (a b : V) :
    Bound (findStep step label n a b) (n*(A+2*B)) := by
  have hk (x : V) (i : Bool) (z : V) : Bound (keep label x i z) B := by
    unfold keep
    split
    · exact ret_bound _ _
    · exact hl _
  induction n generalizing a b with
  | zero => exact ret_bound _ _
  | succ n ih =>
    rw [findStep,show (n+1)*(A+2*B) = A+(B+(B+n*(A+2*B))) by ring]
    apply (ht a b).seq
    intro e
    apply (hk _ _ _).seq
    intro i
    apply (hk _ _ _).seq
    intro j
    split_ifs
    · exact ih _ _
    · exact ret_bound _ _
    · exact ih _ _

end PathPrinting.Blocks.Kruskal
