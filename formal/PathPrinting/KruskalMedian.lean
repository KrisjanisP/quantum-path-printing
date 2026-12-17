module

public import PathPrinting.KruskalTurn

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid

variable {V : Type} [DecidableEq V] {D : SimpleGraph V} {key : Sym2 V → ℕ}
    {a b c : V} {n : ℕ} {T δ : ℝ} {step : V → V → Paid (V × V)}

/-- In cyclic order the maximum reports on two sides are reverses.
The common pin is replaced on the paired side. Rotate the triple to
preserve the orientation of all three inherited segments. -/
def project (step : V → V → Paid (V × V)) : ℕ → V → V → V → Paid V
  | 0, a, _, _ => ret a
  | n+1, a, b, c =>
    if a = b then ret a else if b = c then ret b else if c = a then ret c else
    (step a b).seq fun e => (step b c).seq fun f => (step c a).seq fun g =>
      if e = f.swap then project step n a e.1 c
      else if f = g.swap then project step n b f.1 a
      else project step n c g.1 b

omit [DecidableEq V] in
theorem repeated (h : D.Reachable a c) : Median D a a c a := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  exact ⟨⟨.nil,.nil,by simp⟩,⟨p,hp,p.start_mem_support⟩,⟨p,hp,p.start_mem_support⟩⟩

theorem project_meets (hi : Set.InjOn key D.edgeSet) (ht : 0 ≤ T) (hd : 0 ≤ δ)
    (h : Frame D key step T δ n a b c) :
    Meets (project step n a b c) (Median (tree D key) a b c) (3*n*T) (3*n*δ) := by
  induction n generalizing a b c with
  | zero =>
    obtain ⟨i,j,k,p,q,r,hn,hp,_,_⟩ := h
    have hab : a = b := by by_contra he; have := hp.pos he; omega
    subst b
    exact ret_meets (repeated q.reachable) (by simp) (by simp)
  | succ n ih =>
    obtain ⟨i,j,k,p,q,r,hn,hp,hq,hr⟩ := h
    rw [project]
    split
    · rename_i hab
      subst b
      exact ret_meets (repeated q.reachable) (by positivity) (by positivity)
    rename_i hab
    split
    · rename_i hbc
      subst c
      exact ret_meets (spin (repeated r.reachable)) (by positivity) (by positivity)
    rename_i hbc
    split
    · rename_i hca
      subst a
      exact ret_meets (spin (spin (repeated p.reachable))) (by positivity) (by positivity)
    rename_i hca
    have bill (t : ℝ) : 3*((n+1:ℕ):ℝ)*t = t+(t+(t+3*n*t)) := by push_cast; ring
    rw [bill,bill]
    apply (hp.split p p.isSubwalk_rfl hab).seq (by positivity)
    intro e he
    apply (hq.split q q.isSubwalk_rfl hbc).seq (by positivity)
    intro f hf
    apply (hr.split r r.isSubwalk_rfl hca).seq (by positivity)
    intro g hg
    have hc := triple hi hp.simple hq.simple hr.simple (e := e) (f := f) (g := g) he hf hg
    split
    · rename_i hef
      rw [hef] at he ⊢
      obtain ⟨h',hl⟩ := turn hi hp hq hr hn he hf
      exact (ih h').weaken hl le_rfl le_rfl
    rename_i hef
    split
    · rename_i hfg
      rw [hfg] at hf ⊢
      obtain ⟨h',hl⟩ := turn hi hq hr hp (n := n) (by omega) hf hg
      exact (ih h').weaken (fun m hm => spin (hl m hm)) le_rfl le_rfl
    · rename_i hfg
      have hge := (hc.resolve_left hef).resolve_left hfg
      rw [hge] at hg ⊢
      obtain ⟨h',hl⟩ := turn hi hr hp hq (n := n) (by omega) hg he
      exact (ih h').weaken (fun m hm => spin (spin (hl m hm))) le_rfl le_rfl

theorem project_bound {C : ℕ} (h : ∀ a b, Bound (step a b) C) (n : ℕ) (a b c : V) :
    Bound (project step n a b c) (3*n*C) := by
  induction n generalizing a b c with
  | zero => exact ret_bound _ _
  | succ n ih =>
    rw [project,show 3*(n+1)*C = C+(C+(C+3*n*C)) by ring]
    split
    · exact ret_bound _ _
    split
    · exact ret_bound _ _
    split
    · exact ret_bound _ _
    apply (h _ _).seq
    intro e
    apply (h _ _).seq
    intro f
    apply (h _ _).seq
    intro g
    split_ifs <;> exact ih _ _ _

end PathPrinting.Blocks.Kruskal
