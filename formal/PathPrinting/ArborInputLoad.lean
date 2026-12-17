module

public import PathPrinting.ArborCapture

@[expose] public section
namespace PathPrinting.Physical.Selector.Wiring

variable {X Y : Type} {d r l u p : ℕ}

private theorem tap_pair (x : X) (y : Y) (v : Word d)
    (readA : Tape X r l d → Input u p) (readC : Tape Y r l d → Input u p)
    (h : ∀ t : Replies r l, readC ((y,v),t) = readA ((x,v),t))
    (n : ℕ) (home : Word (u+p)) (O : Label u p → Word r) (b : Bool)
    (i : Option (Fin l)) (ys : Replies r l) (z : Label u p) :
    ∃ t : Replies r l, ∃ w : Label u p,
      (tap n home readA i).eval O b (((x,v),ys),z) = (((x,v),t),w) ∧
      (tap n home readC i).eval O b (((y,v),ys),z) = (((y,v),t),w) := by
  let code := program u p n
  let z' := code.run home (readA ((x,v),ys)) z
  have ha : (switches home readA code).eval O b (((x,v),ys),z) = (((x,v),ys),z') :=
    switches_run home readA code O b _
  have hc : (switches home readC code).eval O b (((y,v),ys),z) = (((y,v),ys),z') := by
    rw [switches_run]
    change (((y,v),ys),code.run home (readC ((y,v),ys)) z) = (((y,v),ys),z')
    rw [h ys]
  let t : Replies r l := match i with
    | none => (xorWord ys.1 (O z'),ys.2)
    | some j => (ys.1,Function.update ys.2 j (xorWord (ys.2 j) (O z')))
  have ha' : access X l d i O (((x,v),ys),z') = (((x,v),t),z') := by
    cases i <;> rfl
  have hc' : access Y l d i O (((y,v),ys),z') = (((y,v),t),z') := by
    cases i <;> rfl
  refine ⟨t,code.run home (readA ((x,v),t)) z',?_,?_⟩
  · simp only [tap,Script.eval_append,Equiv.trans_apply,Script.eval,Equiv.refl_apply]
    rw [ha,ha',switches_run]
  · simp only [tap,Script.eval_append,Equiv.trans_apply,Script.eval,Equiv.refl_apply]
    rw [hc,hc',switches_run]
    change (((y,v),t),code.run home (readC ((y,v),t)) z') =
      (((y,v),t),code.run home (readA ((x,v),t)) z')
    rw [h t]

variable (a : Wiring X u p r l) (c : Wiring Y u p r l) (x : X) (y : Y)
  (hf : c.first y = a.first x) (hr : ∀ v i, c.rest y v i = a.rest x v i)

include hr in
private theorem sweep_pair (n : ℕ) (home : Word (u+p)) (O : Label u p → Word r)
    (b : Bool) (v : Word d) (is : List (Fin l)) (ys : Replies r l) (z : Label u p) :
    ∃ t : Replies r l, ∃ w : Label u p,
      (a.sweep n home is).eval O b (((x,v),ys),z) = (((x,v),t),w) ∧
      (c.sweep n home is).eval O b (((y,v),ys),z) = (((y,v),t),w) := by
  induction is generalizing ys z with
  | nil => exact ⟨ys,z,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨t,w,ha,hc⟩ := tap_pair x y v (fun s => a.rest s.1.1 s.2.1 i)
      (fun s => c.rest s.1.1 s.2.1 i) (fun s => hr s.1 i) n home O b (some i) ys z
    obtain ⟨t',w',ha',hc'⟩ := ih t w
    exact ⟨t',w',
      by simpa only [sweep,Script.eval_append,Equiv.trans_apply,ha] using ha',
      by simpa only [sweep,Script.eval_append,Equiv.trans_apply,hc] using hc'⟩

include hf hr in
theorem load_pair (n : ℕ) (home : Word (u+p)) (O : Label u p → Word r)
    (b : Bool) (v : Word d) (ys : Replies r l) (z : Label u p) :
    ∃ t : Replies r l, ∃ w : Label u p,
      (a.load n home).eval O b (((x,v),ys),z) = (((x,v),t),w) ∧
      (c.load n home).eval O b (((y,v),ys),z) = (((y,v),t),w) := by
  obtain ⟨t,w,ha,hc⟩ := tap_pair x y v (fun s => a.first s.1.1)
    (fun s => c.first s.1.1) (fun _ => hf) n home O b none ys z
  obtain ⟨t',w',ha',hc'⟩ := sweep_pair a c x y hr n home O b v (List.finRange l) t w
  exact ⟨t',w',
    by simpa only [load,Script.eval_append,Equiv.trans_apply,ha] using ha',
    by simpa only [load,Script.eval_append,Equiv.trans_apply,hc] using hc'⟩

theorem load_size (n : ℕ) (home : Word (u+p)) :
    let t := a.load (d := d) n home
    t.count = l+1 ∧ t.length = (l+1)*(1+2*(program u p n).length) := by
  have hs := a.sweep_size (d := d) n home (List.finRange l)
  dsimp only at hs ⊢
  simp only [load,Script.count_append,List.length_append,(tap_size _ _ _ _).1,
    (tap_size _ _ _ _).2,hs.1,hs.2,List.length_finRange]
  refine ⟨Nat.add_comm _ _,?_⟩
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_comm _ _

end PathPrinting.Physical.Selector.Wiring
