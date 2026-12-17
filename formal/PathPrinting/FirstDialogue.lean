module

public import PathPrinting.TreePrefix
public import PathPrinting.ScanDepth
public import PathPrinting.BillScan

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

open scoped Classical
variable {Ω I : Type} {q : Menu Ω} (test : I → Dialogue q Bool)

def through : List I → Dialogue q (Option I)
  | [] => .stop none
  | i :: l => (test i).bind fun b => if b then .stop (some i) else through l

theorem through_once (S : I → q.Index → Prop) (h : ∀ i, (test i).Once (S i))
    (hd : ∀ i j z, S i z → S j z → i = j) (l : List I) (hl : l.Nodup) :
    (through test l).Once (fun z => ∃ i ∈ l, S i z) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [through]
    apply (h i).bind (T := fun z => ∃ j ∈ l, S j z)
    · intro b
      split
      · trivial
      · exact ih hl
    · exact fun _ hz => ⟨i,List.mem_cons_self,hz⟩
    · rintro _ ⟨j,hj,hz⟩
      exact ⟨j,List.mem_cons_of_mem _ hj,hz⟩
    · rintro z h₁ ⟨j,hj,h₂⟩
      exact hi ((hd i j z h₁ h₂).symm ▸ hj)

theorem through_size {F : ∀ i, Finset (q.Answer i)} {N : ℕ}
    (h : ∀ i, FitsSize F (test i) N) (l : List I) :
    FitsSize F (through test l) (1+l.length*(N+1)) := by
  induction l with
  | nil => simpa [through] using FitsSize.stop F (none : Option I)
  | cons i l ih =>
    obtain ⟨U,hu,hc⟩ := ih
    let W := insert (Dialogue.stop (some i)) U
    rw [through]
    refine FitsSize.mono (N := N+W.card) ((h i).bind (W := W) ?_) ?_
    · intro b
      split
      · exact Finset.mem_insert_self _ _
      · exact hc.mono fun _ hx => Finset.mem_insert_of_mem hx
    · have hW : W.card ≤ U.card + 1 := Finset.card_insert_le _ _
      rw [List.length_cons,Nat.succ_mul]
      omega

variable {k : ℕ} (f : Fin (k+1) → Ω → ℝ) (t : ℝ)
  (check : Fin (k+1) → Dialogue q Bool) (extra : ∀ i, q.Answer i → ℕ)

theorem through_spec (w : Ω) (h : ∀ i, (check i).eval w = true ↔ f i w ≤ t) :
    let o := Schedule.first (K := k) (fun z => f z.1 w) t
    let s := through check (List.finRange (k+1))
    (s.eval w,s.fee extra w) = (o,∑ i ∈ Finset.Iic (o.getD (Fin.last k)), (check i).fee extra w) := by
  let d := fun i e => (check i).fee extra e
  have go (l : List (Fin (k+1))) :
      ((through check l).eval w,(through check l).fee extra w) = Tree.scan f d t l w := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [through,eval_bind,fee_bind,Tree.scan]
      by_cases hi : f i w ≤ t
      · simp only [(h i).mpr hi,hi,↓reduceIte,eval,fee,Nat.add_zero,d]
      · simp only [mt (h i).mp hi,hi,Bool.false_eq_true,↓reduceIte,← ih,d]
  exact (go _).trans (congrFun (Tree.scan_eq f d t) w)

end PathPrinting.Dialogue
