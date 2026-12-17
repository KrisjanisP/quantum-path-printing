module

public import PathPrinting.QueryLengths
public import PathPrinting.RawStep

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {A X : Type} {r l d : ℕ}

namespace Script

def Executes (p : Script A X r l d) (home : A) (m j : ℕ)
    (g : Family A (Tape X r l d) r) : Prop :=
  count p = m ∧ p.length = m+j ∧
    ∀ O b x, eval p O b (x,home) = (g O b x,home)

def free (g : Bool → Equiv.Perm (Tape X r l d)) : Script A X r l d :=
  [.localOp (fun b => Equiv.prodCongr (g b) (Equiv.refl _))]

def tap (home : A) (pick : Tape X r l d → A) (i : Option (Fin l)) : Script A X r l d :=
  [.localOp (fun _ => routeTap home pick), .call i, .localOp (fun _ => routeTap home pick)]

theorem free_exec (home : A) (g : Bool → Equiv.Perm (Tape X r l d)) :
    Executes (free g) home 0 1 (fun _ => g) := by
  refine ⟨rfl,rfl,?_⟩
  intro O b x
  simp [free, eval]

theorem tap_exec (home : A) (pick : Tape X r l d → A) (i : Option (Fin l))
    (g : Family A (Tape X r l d) r)
    (h : ∀ O b x, access X l d i O (x,pick x) = (g O b x,pick (g O b x))) :
    Executes (tap home pick i) home 1 2 g := by
  refine ⟨rfl,rfl,?_⟩
  intro O b x
  simp only [tap,eval,Equiv.trans_apply,Equiv.refl_apply,tap_home,h O b,tap_clear]

theorem append_exec {p q : Script A X r l d} {home : A} {m n j k : ℕ}
    {f g : Family A (Tape X r l d) r} (hf : Executes p home m j f)
    (hg : Executes q home n k g) :
    Executes (p ++ q) home (m+n) (j+k) (fun O b => (f O b).trans (g O b)) := by
  rcases hf with ⟨hp,hlp,hep⟩
  rcases hg with ⟨hq,hlq,heq⟩
  refine ⟨by simp [count_append,hp,hq], ?_, ?_⟩
  · simp [hlp,hlq,Nat.add_comm,Nat.add_left_comm]
  · intro O b x
    simp only [eval_append,Equiv.trans_apply,hep,heq]

theorem inverse_exec {p : Script A X r l d} {home : A} {m j : ℕ}
    {f : Family A (Tape X r l d) r} (hf : Executes p home m j f) :
    Executes (inverse p) home m j (fun O b => (f O b).symm) := by
  rcases hf with ⟨hp,hl,he⟩
  refine ⟨by simpa [count_inverse] using hp, by simpa [length_inverse] using hl, ?_⟩
  intro O b x
  rw [eval_inverse]
  apply (Equiv.symm_apply_eq _).mpr
  rw [he,Equiv.apply_symm_apply]

end Script

namespace Batch
variable (B : Batch A X r l d) (home : A)

def leadScript : Script A X r l d := Script.tap home (fun x => B.first x.1.1) none

def laneScript (i : Fin l) : Script A X r l d :=
  Script.tap home (fun x => B.rest x.1.1 x.2.1 i) (some i)

def sweepScript : List (Fin l) → Script A X r l d
  | [] => []
  | i :: is => B.laneScript home i ++ sweepScript is

def computeScript : Script A X r l d := B.leadScript home ++ B.sweepScript home (List.finRange l)

theorem leadScript_exec : Script.Executes (B.leadScript home) home 1 2 (fun O _ => B.lead O) :=
  Script.tap_exec home _ _ _ (fun _ _ _ => rfl)

theorem laneScript_exec (i : Fin l) : Script.Executes (B.laneScript home i) home 1 2 (fun O _ => B.lane O i) :=
  Script.tap_exec home _ _ _ (fun _ _ _ => rfl)

theorem sweepScript_exec (is : List (Fin l)) :
    Script.Executes (B.sweepScript home is) home is.length (2*is.length) (fun O _ => B.sweep O is) := by
  induction is with
  | nil => exact ⟨rfl,rfl,by intro O b x; rfl⟩
  | cons i is ih =>
    have h := Script.append_exec (B.laneScript_exec home i) ih
    simpa only [sweepScript, sweep, List.length_cons, show 1+is.length = is.length+1 by omega,
      show 2+2*is.length = 2*(is.length+1) by omega] using h

theorem computeScript_exec : Script.Executes (B.computeScript home) home (l+1) (2*(l+1))
    (fun O _ => (B.lead O).trans (B.sweep O (List.finRange l))) := by
  have h := Script.append_exec (B.leadScript_exec home) (B.sweepScript_exec home (List.finRange l))
  simpa only [computeScript,List.length_finRange, show 1+l = l+1 by omega,
    show 2+2*l = 2*(l+1) by omega] using h

/-- A shared compute schedule, controlled copy, and its inverse. -/
def controlledScript (first : X → A) (rest : X → Word r → Fin l → A)
    (out : Bool → X → Replies r l → Word d) : Script A X r l d :=
  let t (b : Bool) : Batch A X r l d := ⟨first,rest,out b⟩
  let c := (t true).computeScript home
  c ++ Script.free (fun b => (t b).copy) ++ Script.inverse c

theorem controlledScript_exec (first : X → A) (rest : X → Word r → Fin l → A)
    (out : Bool → X → Replies r l → Word d) :
    Script.Executes (controlledScript home first rest out) home (2*(l+1)) (4*(l+1)+1)
      (fun O b => (Batch.mk first rest (out b)).run O) := by
  let t (b : Bool) : Batch A X r l d := ⟨first,rest,out b⟩
  have hc := (t true).computeScript_exec home
  have h := Script.append_exec (Script.append_exec hc (Script.free_exec home (fun b => (t b).copy)))
    (Script.inverse_exec hc)
  have hs (O : A → Word r) (b : Bool) (is : List (Fin l)) :
      (t b).sweep O is = (t true).sweep O is := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [sweep,sweep,ih]; rfl
  change Script.Executes ((t true).computeScript home ++ Script.free (fun b => (t b).copy) ++
    Script.inverse ((t true).computeScript home)) home _ _ (fun O b => (t b).run O)
  simp only [run, hs]
  rw [show (l+1+0+(l+1)) = 2*(l+1) by omega,
    show 2*(l+1)+1+2*(l+1) = 4*(l+1)+1 by omega] at h
  exact h

end Batch

namespace Adapter
variable {V : Type} {p q : ℕ} (B : Adapter V A p r l)
  (enc : V × Loc p q ↪ Word d) (s : V) (retain : V → V → Bool) (home : A)

def batchScript : Script A (Word d) r l d :=
  Batch.controlledScript home (B.batch enc s retain true).first
    (B.batch enc s retain true).rest (fun b => (B.batch enc s retain b).out)

theorem batchScript_exec : Script.Executes (B.batchScript enc s retain home) home
    (2*(l+1)) (4*(l+1)+1) (fun O b => (B.batch enc s retain b).run O) := by
  exact Batch.controlledScript_exec home _ _ _

def moveScript : Script A (Word d) r l d :=
  B.batchScript enc s retain home ++ Script.free (cross d r l) ++ B.batchScript enc s retain home

theorem moveScript_exec : Script.Executes (B.moveScript enc s retain home) home
    (4*(l+1)) (8*(l+1)+3) (fun O b => B.move O enc s retain b) := by
  have h := Script.append_exec (Script.append_exec (B.batchScript_exec enc s retain home)
    (Script.free_exec home (cross d r l))) (B.batchScript_exec enc s retain home)
  change Script.Executes _ _ _ _ (fun O b => ((B.batch enc s retain b).run O).trans
    (cross d r l b) |>.trans ((B.batch enc s retain b).run O))
  rw [show 2*(l+1)+0+2*(l+1) = 4*(l+1) by omega,
    show 4*(l+1)+1+1+(4*(l+1)+1) = 8*(l+1)+3 by omega] at h
  exact h

end Adapter

namespace Head
variable {V : Type} {p : ℕ} (H : Head V p d) (B : Adapter V A p r l) (s : V) (home : A)

def shiftScript : Script A (Word d) r l d :=
  match H with
  | .idle => []
  | .live e _ _ k => B.moveScript e s k home

def fetchScript : Script A (Word d) r l d :=
  match H with
  | .idle => []
  | .live e _ _ k => B.batchScript e s k home

theorem shiftScript_spec : Script.Executes (H.shiftScript B s home) home
    (H.active*(4*(l+1))) (H.active*(8*(l+1)+3)) (H.shift B s) := by
  cases H with
  | idle => simp only [active,zero_mul]; exact ⟨rfl,rfl,by intro O b x; rfl⟩
  | live e _ _ k => simpa [shiftScript,active,shift] using B.moveScript_exec e s k home

theorem fetchScript_spec : Script.Executes (H.fetchScript B s home) home
    (H.active*(2*(l+1))) (H.active*(4*(l+1)+1)) (H.fetch B s) := by
  cases H with
  | idle => simp only [active,zero_mul]; exact ⟨rfl,rfl,by intro O b x; rfl⟩
  | live e _ _ k => simpa [fetchScript,active,fetch] using B.batchScript_exec e s k home

end Head
end PathPrinting.Physical
