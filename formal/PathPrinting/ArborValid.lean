module

public import PathPrinting.ArborBound

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

open Dialogue Search

private theorem expand_uses {Ω Ψ A : Type} {q : Menu Ω} {r : Menu Ψ}
    {P : r.Index → Prop} {charge : ℕ → Dialogue r Unit}
    {read : ∀ i, Dialogue r (q.Answer i)} {slack : ∀ i, q.Answer i → ℕ}
    (hc : ∀ w, (charge w).Uses P) (hr : ∀ i, (read i).Uses P) (t : Dialogue q A) :
    (t.expand charge read slack).Uses P := by
  induction t with
  | stop => trivial
  | ask i k ih =>
    rw [Dialogue.expand]
    exact (hr i).bind fun x => (hc (slack i x)).bind fun _ => ih x

private theorem settle_uses {Ω Ψ A : Type} {q : Menu Ω} {r : Menu Ψ}
    {P : r.Index → Prop} {charge : ℕ → Dialogue r Unit}
    {read : ∀ i, Dialogue r (q.Answer i)} {price : A → ℕ}
    (hc : ∀ w, (charge w).Uses P) (hr : ∀ i, (read i).Uses P)
    (t : Dialogue q A) (s : ℕ) : (t.settle charge read price s).Uses P := by
  induction t generalizing s with
  | stop x =>
    rw [Dialogue.settle]
    exact (hc (price x - s)).post _
  | ask i k ih =>
    rw [Dialogue.settle]
    exact (hr i).bind fun x => ih x _

private theorem ballot_uses {Ω : Type} {q : Menu Ω} {P : q.Index → Prop}
    {t : Dialogue q Bool} (ht : t.Uses P) (n : ℕ) : (t.ballot n).Uses P := by
  have go (k : ℕ) (j : Fin (n+1)) (h : j.val+k ≤ n) :
      (ballot.go t n k j h).Uses P := by
    induction k generalizing j with
    | zero => trivial
    | succ k ih =>
      rw [ballot.go]
      exact ht.bind fun _ => ih _ _
  exact go _ _ _

def dry {V : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}
    (i : Op b c a) : Prop := opOK i ∧ i ≠ .draw

variable {V : Type} [Fintype V] {a : ℕ} {b : Setup V} {c : V → ℕ}

private theorem issue_uses {i : Op b c a} (hi : opOK i) (hne : i ≠ .draw) :
    (issue i).Uses dry :=
  Dialogue.Uses.request (q := panel b c a) ⟨hi, hne⟩

private theorem reserve_uses (w : ℕ) : (reserve w : Micro b c a Unit).Uses dry :=
  issue_uses trivial (fun h => nomatch h)

private theorem search_uses (u : Site V a) (m : Mode V a) (x y : V)
    (hu : SizeOK V u.T) : (search b c u m x y).Uses dry := by
  unfold search searchWith
  apply settle_uses reserve_uses
  intro i
  rcases i with t | ⟨j,l⟩
  · rw [poll]
    apply ballot_uses
    rcases t.2 with t | ⟨i,⟨e,x,y⟩ | ⟨j,h,x,y⟩⟩ <;>
      rw [testOp] <;> exact issue_uses hu (fun h => nomatch h)
  · rw [poll]
    exact issue_uses hu (fun h => nomatch h)

private theorem readPlan_uses {I A : Type} {u : Site V a} {n : ℕ}
    (D : I → Limit V → Focus V a) (t : (base b c u).RScan (names V) n I A)
    (hu : SizeOK V u.T) : (readPlan b c u D t).Uses dry := by
  unfold readPlan
  apply expand_uses reserve_uses
  intro i
  apply ballot_uses
  rcases i with ⟨z,t | ⟨j,k⟩⟩ <;> rw [labelOp] <;>
    exact issue_uses hu (fun h => nomatch h)

theorem lower_dry {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
    (i : Call V a) (hi : callOK i) (hne : i ≠ .draw) : (lower b c i).Uses dry := by
  cases i with
  | scale =>
    unfold lower scaleScanOp scaleWith
    apply expand_uses reserve_uses
    intro i
    apply ballot_uses
    exact issue_uses trivial (fun h => nomatch h)
  | draw => exact (hne rfl).elim
  | root T z =>
    unfold lower rootScanOp rootWith
    apply Dialogue.Uses.post
    apply expand_uses reserve_uses
    intro i
    apply ballot_uses
    exact issue_uses hi (fun h => nomatch h)
  | edge u m x y =>
    unfold lower edgeOp
    exact (search_uses u (some m) x y hi).post _
  | estimate u =>
    unfold lower estimateOp
    exact (search_uses u none u.x u.x hi).post _
  | read u k =>
    unfold lower lookupOp lookupWith
    exact readPlan_uses _ _ hi
  | tag u x y U B =>
    unfold lower tagOp tagWith
    exact readPlan_uses _ _ hi

private theorem dry_ok {A : Type} (t : Micro b c a A) (ht : t.Uses dry) : t.Uses opOK := by
  induction t with
  | stop => trivial
  | ask i k ih => exact ⟨ht.1.1, fun x => ih x (ht.2 x)⟩

theorem lower_ok {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
    (i : Call V a) (hi : callOK i) : (lower b c i).Uses opOK := by
  cases i
  case draw => exact Dialogue.Uses.request (q := panel b c a) trivial
  all_goals exact dry_ok _ (lower_dry b c _ hi (fun h => nomatch h))

end PathPrinting.Forest.Arbor
