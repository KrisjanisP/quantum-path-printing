module

public import PathPrinting.ShotStock
public import PathPrinting.SortProbe

@[expose] public section
noncomputable section
namespace PathPrinting.Job
open Paid

theorem hits_le {n : ℕ} (v : Fin n → Bool) : hitsIn v ≤ n := by
  unfold hitsIn
  calc
    ∑ i, (v i).toNat ≤ ∑ _i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases v i <;> simp
    _ = n := by simp

/-- Issue the specified bit request and reserve the rest of its stretched charge. -/
def ticketJob (P : Inventory) (d : ℕ) {k : ℕ} (hk : 0 < k)
    {μ : PMF Bool} {w : ℕ} (op : P.Item Bool μ w) : Job P d k 0 (ticket μ w) := by
  have hw : w ≤ k*w := Nat.le_mul_of_pos_left w hk
  refine ⟨.ask μ w op (fun b => .gap (k*w-w) (.done b)),?_⟩
  rw [Blueprint.erase,Timetable.flat,Recipe.law]
  simp only [Blueprint.erase,Timetable.flat,Recipe.bill,Paid.seq,ticket,PMF.bind_map,
    PMF.pure_map,PMF.map_comp,Function.comp_def,zero_add,Nat.add_sub_of_le hw]
  rw [← PMF.bind_pure_comp]
  rfl

/-- Issue every bit and keep only the number of replies still due and the
running count. The collected row is used in the law, not in the plan. -/
def tallyJob (P : Inventory) (d : ℕ) {k : ℕ} (hk : 0 < k)
    {μ : PMF Bool} {w : ℕ} (op : P.Item Bool μ w)
    {n : ℕ} (j : ℕ) (a : Fin (n+1)) (h : a.val+j ≤ n) :
    Job P d k 0 ((Paid.collect j (fun _ => ticket μ w)).send fun xs =>
      (⟨a.val+hitsIn xs,Nat.lt_succ_of_le ((Nat.add_le_add_left (hits_le xs) _).trans h)⟩ :
        Fin (n+1))) := by
  induction j generalizing a with
  | zero =>
    refine (Job.pure a).same ?_
    rw [Paid.collect,Paid.send_ret]
    apply congrArg Paid.ret
    apply Fin.ext
    simp [hitsIn]
  | succ j ih =>
    refine ((ticketJob P d hk op).seq (b := 0) (fun b =>
      ih (Recipe.bump a h b) (Recipe.bump_room a h b))).same ?_
    simp only [Paid.collect,Paid.send_seq,Paid.send_send]
    congr 1
    funext b
    congr 1
    funext xs
    apply Fin.ext
    simp only [Recipe.bump,hitsIn_cons,Nat.add_assoc]

end PathPrinting.Job

namespace PathPrinting.Electrical.Dial
open Paid Schedule

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {d k : ℕ} {w : Bounds}

/-- A charged count using the probe operation and cut list supplied by the
permit, without selecting a numerical recipe. -/
def probeJob (S : Socket G I) (C : Dial V) (hk : 0 < k)
    (x y : V) (q : ℕ) (t : Permit w G D C.P q) :
    Job (stock S C.c w) d k 0 (C.countProbe D x y (2^q)) := by
  refine (Job.tallyJob (stock S C.c w) d hk
    (.inl ⟨.probe C.P D t.cuts.le x y q (C.i,true),t⟩)
    C.P.shots (0 : Fin (C.P.shots+1)) (by simp)).same ?_
  unfold countProbe
  rw [Confidence.chargedRow_collect]
  congr 1
  funext xs
  exact Fin.ext (Nat.zero_add _)

theorem probeJob_law (S : Socket G I) (C : Dial V) (hk : 0 < k)
    (x y : V) (q : ℕ) (t : Permit w G D C.P q) (u e : ℕ) (h : u ≤ e) :
    ((C.probeJob (d := d) S hk x y q t).code.run u e).law =
      (stretch k (C.countProbe D x y (2^q))).timeout (e-u) :=
  Job.run_law _ u e h

end PathPrinting.Electrical.Dial
