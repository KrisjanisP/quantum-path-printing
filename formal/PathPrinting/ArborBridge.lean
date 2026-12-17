module

public import PathPrinting.ArborLocal
public import PathPrinting.ArborEdge
public import PathPrinting.ArborRead

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph SeedWalk CutPlan

variable {V : Type} [Fintype V] (b : Setup V) {a : ℕ} (T : ℕ) (z : Symbol V a)
    (s : Frames V a) (A : Dates V a) (x : V)

/-- The boundary pair came from a sample. Its original adjacency is
known, so only check the deletion mask of the most recent checkpoint. -/
def save : Option (V × V) → Script V a (Option (Label V a))
  | none => .stop none
  | some (u,v) =>
    if checkBlock b T z A (latest s) s(u,v) then .stop none else
      let old := Site.mk T z A (latest s) x
      let now := Site.mk T z A s.length x
      (ask (.estimate old)).bind fun U =>
        (ask (.estimate now)).bind fun B =>
          ask (.tag old u v U B)

variable {G : SimpleGraph V} (c : V → ℕ) (p : G.Walk b.s b.t)

theorem estimate_eq (u : Site V a) :
    Dialogue.serve (q := alphabet V a) (A := ℕ) (respond b G c) (ask (.estimate u)) =
    (loaded b p c u.T u.z).estimate u.i
      ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i) u.x := by
  refine (serve_ask (respond b G c) (.estimate u)).trans ?_
  simp only [respond,view_eq b p]
  rfl

theorem tag_eq (u : Site V a) (y v : V) (U B : ℕ)
    (h : ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i).Adj y v) :
    Dialogue.serve (q := alphabet V a) (A := Option (Label V a))
      (respond b G c) (ask (.tag u y v U B)) =
    (loaded b p c u.T u.z).tag u.i
      ((scheme p u.T (a+3)).filterAt (seeds b.e u.z.1) u.A u.i) u.x y v U B :=
  (serve_ask (respond b G c) (.tag u y v U B)).trans (forward_eq b c p u y v U B h)

/-- Equality only on supported exits is essential. An arbitrary pair of
labels handed to `save` from outside need not be an original edge. -/
theorem save_eq {o : Option (V × V)} {w : ℕ}
    (hs : (o,w) ∈ ((loaded b p c T z).boundary s A x).support) :
    (save b T z s A x o).serve (respond b G c) =
      (loaded b p c T z).chooseCode s A x o := by
  classical
  rcases o with _ | ⟨u,v⟩
  · rfl
  have he := (loaded b p c T z).boundary_adj s A x hs
  have h := kept_iff b p T z A (latest s) he
  let D := loaded b p c T z
  let K := (scheme p T (a+3)).filterAt D.σ A (latest s)
  let J := (scheme p T (a+3)).filterAt D.σ A s.length
  change _ = if K.Adj u v then
    (D.estimate (latest s) K x).seq (fun U =>
      (D.estimate s.length J x).seq (fun B => D.tag (latest s) K x u v U B))
    else Paid.ret none
  rw [save,checkBlock_eq]
  cases hk : block b T z A (latest s) s(u,v) with
  | true =>
    have hn : ¬K.Adj u v := fun hv => Bool.noConfusion (hk.symm.trans (h.mp hv))
    rw [ite_eq_right hn]
    rfl
  | false =>
    have hy : K.Adj u v := h.mpr hk
    rw [ite_eq_left hy,ite_eq_right Bool.false_ne_true]
    simp only [Dialogue.serve_bind,estimate_eq b c p]
    refine Paid.seq_congr _ fun U _ _ => Paid.seq_congr _ fun B _ _ => ?_
    exact tag_eq b c p ⟨T,z,A,latest s,x⟩ u v U B hy

end PathPrinting.Forest.Arbor
