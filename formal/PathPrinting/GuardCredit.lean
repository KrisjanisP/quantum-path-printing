module

public import PathPrinting.FirstPositive
public import PathPrinting.PrepPositive
public import PathPrinting.WriteSlot

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

/-- A leaf conversion and each pop use a unit of credit. A descent
and a move to a sibling each add one unit. -/
def Control.credit (x : Q.Control r L) :=
  x.frames.length + (match x.phase with | .enter => 1 | .back => 0)

namespace Meter
variable [Fintype V] (D : Meter Q r L)

theorem edge_positive (i : ℕ) (K : SimpleGraph V) (x : V)
    (P : Sym2 V → Bool) (a b : V) : Paid.Positive (D.edge i K x P a b) := by
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  simp only [edge]
  apply Paid.Positive.send
  exact Search.firstCall_pos _ _ _ _

theorem descend_positive (hL : 0 < Q.L) (s : Stack r L) (A : Q.Stamps) (x : V) :
    Paid.Positive (D.descend s A x) := by
  unfold descend
  apply Paid.positive_tail
  intro e
  apply Paid.Positive.seq
  simp only [prepare]
  exact Q.prep_positive _ _ _ _ _ _ hL (fun _ => D.edge_positive _ _ _ _)

theorem sibling_positive (n : ℕ) (tag : Option (Code r L)) (s : Stack r L)
    (A : Q.Stamps) (x : V) : Paid.Positive (D.sibling n tag s A x) := by
  unfold sibling
  apply Paid.positive_tail
  intro e
  apply Paid.Positive.send
  exact D.edge_positive _ _ _ _ _ _

private theorem descend_shape (s : Stack r L) (A : Q.Stamps) (x : V)
    (y : Q.Control r L) (out : List V) (w : ℕ)
    (h : (some (y,out),w) ∈ (D.descend s A x).support) :
    y.credit = s.length + 2 := by
  unfold descend Paid.seq at h
  obtain ⟨_,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨b,hb,h₁⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  obtain ⟨_,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
  obtain ⟨c,hc,h₂⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  unfold Paid.send at hc
  obtain ⟨_,_,h₃⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have e₁ : b.1 = some (y,out) := congrArg Prod.fst h₁
  have e₂ := congrArg Prod.fst h₂
  dsimp only at e₂
  have he := (congrArg Prod.fst h₃).trans (e₂.trans e₁)
  dsimp only at he
  split at he
  · simp only [Option.some.injEq,Prod.mk.injEq] at he
    rw [← he.1]
    rfl
  · contradiction

private theorem sibling_shape (n : ℕ) (tag : Option (Code r L)) (s : Stack r L)
    (A : Q.Stamps) (x : V) (y : Q.Control r L) (out : List V) (w : ℕ)
    (h : (some (y,out),w) ∈ (D.sibling n tag s A x).support) :
    y.credit = s.length + 2 := by
  unfold sibling Paid.seq at h
  obtain ⟨_,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨b,hb,h₁⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  unfold Paid.send at hb
  obtain ⟨c,_,h₂⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  have e₁ : b.1 = some (y,out) := congrArg Prod.fst h₁
  have he := (congrArg Prod.fst h₂).trans e₁
  dsimp only at he
  cases ho : c.1 with
  | none => simp [ho] at he
  | some p =>
    simp [ho] at he
    rw [← he.1]
    rfl

theorem step_credit (hL : 0 < Q.L) (x y : Q.Control r L) (out : List V) (w : ℕ)
    (h : (some (y,out),w) ∈ (D.step x).support) :
    1 + y.credit ≤ x.credit + 2*w := by
  rcases x with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [step] at h
    split at h
    · simp [Paid.ret] at h
      simp [h.1.1,Control.credit]; omega
    split at h
    · have hp : 0 < w := D.descend_positive hL s A x _ h
      rw [D.descend_shape _ _ _ _ _ _ h]
      simp only [Control.credit]
      omega
    · simp [Paid.ret] at h
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,s⟩
    · simp [step,Paid.ret] at h
    · simp [step,Paid.ret] at h
    · simp [step,Paid.ret] at h
      simp [h.1.1,Control.credit]; omega
    · rw [step] at h
      have hp : 0 < w := D.sibling_positive _ _ _ _ _ _ h
      rw [D.sibling_shape _ _ _ _ _ _ _ _ h]
      simp only [Control.credit,List.length_cons]
      omega

theorem guard_credit (hL : 0 < Q.L) (B : ℕ) (write : Bool)
    (x : Q.Control r L) (n : ℕ) (y : Q.Control r L) (m : ℕ) (out : List V) (w : ℕ)
    (h : (some (y,m,out),w) ∈ (D.guard B write x n).support) :
    1 + y.credit ≤ x.credit + 2*w := by
  simp only [guard] at h
  split at h
  · unfold Paid.send at h
    obtain ⟨⟨_ | ⟨z,o⟩,k⟩,hz,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    · simp at he
    · simp only [Option.map_some,Prod.mk.injEq,Option.some.injEq] at he
      rcases he with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
      exact D.step_credit hL x z o k hz
  · simp [Paid.ret] at h

end Meter
end PathPrinting.Forest.CutPlan
