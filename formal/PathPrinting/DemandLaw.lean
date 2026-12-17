module

public import PathPrinting.Expose
public import PathPrinting.Dialogue
public import PathPrinting.TrimRecipe

@[expose] public section
noncomputable section
namespace PathPrinting

variable {Ω D A X : Type} {q : Menu Ω} {P : Pricing} {m : PMF D}

def remaining (s : ℕ) (z : A × ℕ) : A × ℕ := (z.1,z.2-s)

theorem Dialogue.eval_congr (t : Dialogue q A) {u v : Ω}
    (h : ∀ j, q.read j u = q.read j v) : t.eval u = t.eval v := by
  induction t with
  | stop => rfl
  | ask i _ ih => rw [eval,eval,h i,ih]

/-- Substitute a representative only after applying `g`, which cannot
distinguish two raw cells giving the same reply. -/
theorem Builds.reveal {Y : Type} (g : D → A × ℕ) {p : PMF X} {put : X → D → D}
    {s w : ℕ} {reply : X → Y} (ok : P Y (p.map reply) w)
    (hl : p.bind (fun x => m.map (put x)) = m)
    (hg : ∀ x y, reply x = reply y → ∀ d, g (put x d) = g (put y d))
    (hc : ∀ d, s+w ≤ (g d).2)
    (h : ∀ x, Builds P (m.map fun d => remaining (s+w) (g (put x d)))) :
    Builds P (m.map fun d => remaining s (g d)) := by
  have : Nonempty X := p.support_nonempty.to_subtype.map Subtype.val
  let rep := Function.invFun reply
  have he : (ticket (p.map reply) w).seq
      (fun b => m.map fun d => remaining (s+w) (g (put (rep b) d))) =
      m.map (fun d => remaining s (g d)) := by
    conv_rhs => arg 2; rw [← hl]
    rw [Paid.seq,ticket,PMF.bind_map,PMF.bind_map,PMF.map_bind]
    congr 1
    funext x
    simp only [Function.comp_def,PMF.map_comp]
    congr 1
    funext d
    have := hc (put x d)
    rw [hg _ x (Function.invFun_eq ⟨x,rfl⟩)]
    simp only [remaining,Prod.mk.injEq,true_and]
    omega
  rw [← he]
  exact (Builds.ask ok).seq (fun b => h (rep b))

/-- Specialize an adaptive tree to the replies already fixed on its
branch. The proof-side table never occurs as a random request. -/
theorem Dialogue.demand (t : Dialogue q (A × ℕ)) (v : D → Ω) (h : Exposes P q m v)
    (s : ℕ) (hc : ∀ d, s + t.work (v d) ≤ (t.eval (v d)).2) :
    Builds P (m.map fun d => remaining s (t.eval (v d))) := by
  induction t generalizing v s with
  | stop a =>
    change Builds P (m.map (Function.const D (remaining s a)))
    rw [PMF.map_const]
    exact Builds.pure _ _ _
  | ask i next ih =>
    simp only [eval,work] at hc ⊢
    rcases h i with ⟨b,hb⟩ | ⟨X,p,put,ans,ok,law,hi,ho⟩
    · simp only [hb] at hc ⊢
      apply ih b v h s
      intro d
      exact le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) (hc d)
    · apply Builds.reveal (fun d => (next (q.read i (v d))).eval (v d)) ok law
      · intro x y he d
        apply Dialogue.eval_congr (.ask i next)
        intro j
        by_cases e : j = i
        · subst j; rw [hi,hi,he]
        · rw [ho j e,ho j e]
      · intro d
        exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (hc d)
      · intro x
        have hf := h.fix (i := i) (put x) (ans x) (hi x) (fun j hj => ho j hj x)
        simp only [hi]
        apply ih (ans x) _ hf
        intro d
        have hh := hc (put x d)
        simpa only [hi,Nat.add_assoc] using hh

theorem Tree.demand {f : Ω → A × ℕ} (ht : Tree q f (fun w => (f w).2))
    {v : D → Ω} (h : Exposes P q m v) :
    Builds P (m.map fun d => f (v d)) := by
  obtain ⟨t,he,hc⟩ := ht.dialogue
  have hl := t.demand v h 0 (fun d => by rw [he,Nat.zero_add]; exact hc _)
  simpa only [he,remaining,Nat.sub_zero,Prod.mk.eta] using hl

end PathPrinting
