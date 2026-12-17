module

public import PathPrinting.TreeKeep
public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks
open SimpleGraph Paid

inductive Reply (V : Type)
  | stop
  | reject
  | advance (m : V)

variable {V : Type}

def outward (poll : V → Paid (Reply V)) : ℕ → V → Paid (Option V)
  | 0, _ => ret none
  | n+1, z => (poll z).seq fun
      | .stop => ret (some z)
      | .reject => ret none
      | .advance m => outward poll n m

theorem outward_bound {poll : V → Paid (Reply V)} {C : ℕ} (h : ∀ z, Bound (poll z) C)
    (n : ℕ) (z : V) : Bound (outward poll n z) (n*C) := by
  induction n generalizing z with
  | zero => exact ret_bound _ _
  | succ n ih =>
    rw [outward,Nat.succ_mul,add_comm (n*C)]
    apply (h _).seq
    rintro (_|_|m)
    · exact ret_bound _ _
    · exact ret_bound _ _
    · exact ih _

variable [Fintype V] {G T : SimpleGraph V} {x y z : V} {w : ℕ}
    {L A δ : ℝ} {S : Set V} {poll : V → Paid (Reply V)}

/-- On every good transcript, a returned value is sound. A live
trial must also return a value. Liveness is not a controller input. -/
def Trial {α : Type} (live : Prop) (P : α → Prop) : Option α → Prop
  | none => ¬live
  | some a => P a

def Progress (G T : SimpleGraph V) (x y z : V) (L : ℝ) (live : Prop) : Reply V → Prop
  | .stop => Stop G x y z L
  | .reject => ¬live
  | .advance m => ∃ u v, Move G T x y z m u v

def Reached (G T : SimpleGraph V) (x y z : V) (S : Set V) (L : ℝ) (r : Option V) : Prop :=
  ∃ m ∈ S, r = some m ∧ Stop G x y m L ∧ Leads T x m z

/-- Every move takes one of the block's at most w available edges.
The extra round allows the final comparison to report a stop. -/
theorem outward_meets {live : Prop} (ht : T.IsAcyclic) (hd : T ≤ G) (hw : Bounded (core G x y) w)
    (hs : Block (core G x y) S) (hz : z ∈ S) (ho : OnRoute T x y z)
    (ha : 0 ≤ A) (hδ : 0 ≤ δ)
    (hp : ∀ z ∈ S, OnRoute T x y z → Meets (poll z) (Progress G T x y z L live) A δ) :
    Meets (outward poll (w+1) z) (Trial live (fun m => Reached G T x y z S L (some m)))
      (((w+1:ℕ):ℝ)*A) (((w+1:ℕ):ℝ)*δ) := by
  suffices h : ∀ n z es, z ∈ S → OnRoute T x y z → Retired G T x z S es → w < es.length+n →
      Meets (outward poll n z) (Trial live (fun m => Reached G T x y z S L (some m))) (n*A) (n*δ) from
    h _ _ [] hz ho (Retired.start hd _ _ _) (by simp)
  intro n
  induction n with
  | zero =>
    intro z es _ _ r hn
    have := hw.restarts hs r.peel
    omega
  | succ n ih =>
    intro z es hz ho r hn
    rw [outward,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm _ A,add_comm _ δ]
    apply (hp z hz ho).seq (by positivity)
    rintro (_|_|m) h
    · exact ret_meets ⟨z,hz,rfl,h,fun p => p.end_mem_support⟩ (by positivity) (by positivity)
    · exact ret_meets h (by positivity) (by positivity)
    · obtain ⟨u,v,hm⟩ := h
      obtain ⟨hm',r'⟩ := r.extend ht hs hz hm
      have hlead := hm.early.1.must ht
      have hy := (hlead.trans (ho.must ht)).on ho.reach
      apply (ih m _ hm' hy r' (by simp; omega)).weaken _ le_rfl le_rfl
      rintro (_|e) h
      · exact h
      · obtain ⟨a,hs,he,hstop,hl⟩ := h
        exact ⟨a,hs,he,hstop,hl.trans hlead⟩

end PathPrinting.Blocks
