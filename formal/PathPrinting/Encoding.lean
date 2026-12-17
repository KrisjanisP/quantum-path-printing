module

public import PathPrinting.GraphTag
public import PathPrinting.LabelFamily

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {K : SimpleGraph V} (Q : Search K) {r L : ℕ}

abbrev TagId (r L : ℕ) :=
  Fin L × (Unit ⊕ Fin (2^r) ⊕ Fin (2^r) × Fin (2^r))

/-- In the non-retained case the first predicate is empty. The diagonal
pair (root,root) covers an absent exit. No forward set is enumerated. -/
def tagTask (f : V ↪ Bits r) (u v : V) (τ : Fin L → Seed r)
    (j : Fin (r+1)) (a : TagId r L) : LabelTask V r := by
  classical
  let b := bucketAt f Q.c (τ a.1) j
  exact match a.2 with
  | .inl _ =>
    if K.Adj u v then ⟨K.deleteEdges {s(u,v)},v,b,Set.univ⟩
    else ⟨K,Q.root,b,∅⟩
  | .inr (.inl k) => ⟨K,Q.root,byRank f,{y | (b y).val = k.val}⟩
  | .inr (.inr (k,z)) =>
    ⟨K,Q.root,byRank f,{y | (b y).val = k.val ∧ (byRank f y).val ≠ z.val}⟩

omit [Fintype V] in
lemma tag_supported (f : V ↪ Bits r) (u v : V) (hu : K.Reachable Q.root u)
    (τ : Fin L → Seed r) (j : Fin (r+1)) :
    ∀ a, Q.Supported (Q.tagTask f u v τ j a) := by
  classical
  rintro ⟨i,_ | k | ⟨k,z⟩⟩
  · by_cases h : K.Adj u v
    · simp only [tagTask,ite_eq_left h]
      exact ⟨K.deleteEdges_le _,hu.trans h.reachable⟩
    · simp only [tagTask,ite_eq_right h]
      exact ⟨le_rfl,Reachable.rfl⟩
  · exact ⟨le_rfl,Reachable.rfl⟩
  · exact ⟨le_rfl,Reachable.rfl⟩

def replies (e : Q.Reports (TagId r L) r) (i : Fin L) : Replies where
  first := Q.result e (i,.inl ())
  read k := if hk : k < 2^r then Q.result e (i,.inr (.inl ⟨k,hk⟩)) else none
  exceptAt k z :=
    if hk : k < 2^r then
      if hz : z < 2^r then Q.result e (i,.inr (.inr (⟨k,hk⟩,⟨z,hz⟩))) else none
    else none

theorem replies_correct (f : V ↪ Bits r) (u v : V) (hu : K.Reachable Q.root u)
    (τ : Fin L → Seed r) (j : Fin (r+1)) (n : ℕ) (e : Q.Reports (TagId r L) r)
    (he : Q.LabelsReady (Q.tagTask f u v τ j) n e) (i : Fin L) :
    GraphReplies f Q.c K Q.root u v (τ i) j (Q.replies e i) := by
  classical
  constructor
  · obtain ⟨_,_,_,_,h,_⟩ := he (i,.inl ())
    by_cases h' : K.Adj u v <;>
      simpa [tagTask,replies,far,h',hu] using h
  · intro k hk
    obtain ⟨_,_,_,_,h,_⟩ := he (i,.inr (.inl ⟨k,hk⟩))
    simpa only [replies,dite_eq_left hk,tagTask,Set.mem_ofPred_eq] using h
  · intro k hk z hz
    obtain ⟨_,_,_,_,h,_⟩ := he (i,.inr (.inr (⟨k,hk⟩,⟨z,hz⟩)))
    simpa only [replies,dite_eq_left hk,dite_eq_left hz,tagTask,Set.mem_ofPred_eq] using h

def Encodes (f : V ↪ Bits r) (u v : V) (τ : Fin L → Seed r)
    (J : SimpleGraph V) (U D n : ℕ) (e : Q.Reports (TagId r L) r) : Prop :=
  let d := ∑ z ∈ zone J Q.root, Q.c z
  let j := widthExp r (64*U)
  Q.LabelsReady (Q.tagTask f u v τ j) n e ∧
    match encode j U D (Q.replies e) with
    | none => (∑ z ∈ far K Q.root u v, Q.c z) * (∑ z ∈ zone K Q.root, Q.c z) < d^2
    | some a => (region f Q.c K Q.root u v).Certified τ j d U D a

/-- Once admissible estimates and the tag tape have been selected,
sample a fresh family of threshold answers. Its failure probability
accounts for all adaptive bucket and exclusion choices. -/
theorem encode_failure (hQ : Q.Valid) (f : V ↪ Bits r) (u v : V)
    (hu : K.Reachable Q.root u) (τ : Fin L → Seed r) (hL : 0 < L)
    (hw : (region f Q.c K Q.root u v).Works τ)
    (J : SimpleGraph V) (hJ : J ≤ K) (U D : ℕ)
    (hU : (∑ z ∈ zone K Q.root, Q.c z) ≤ U)
    (hU' : U ≤ 1024*(∑ z ∈ zone K Q.root, Q.c z))
    (hD : (∑ z ∈ zone J Q.root, Q.c z) ≤ D)
    (hD' : D ≤ 1024*(∑ z ∈ zone J Q.root, Q.c z))
    (δ : ℝ) (hδ : 0 < δ) :
    let n := Q.labelTrials (TagId r L) r δ
    let T := Q.tagTask f u v τ (widthExp r (64*U))
    (Q.labelLaw T).real {ω | ¬ Q.Encodes f u v τ J U D n (Confidence.estimate n ω)} ≤ δ := by
  let _ : NeZero L := ⟨hL.ne'⟩
  apply (MeasureTheory.measureReal_mono ?_).trans
    (Q.labels hQ _ (Q.tag_supported f u v hu τ (widthExp r (64*U))) δ hδ)
  intro ω hbad hg
  exact hbad ⟨hg,graph_encode f Q.c K Q.root u v τ hw J hJ hQ.positive U D hU hU' hD hD'
    _ (Q.replies_correct f u v hu τ _ _ _ hg)⟩

omit [Fintype V] in
theorem tag_slots : Fintype.card (Q.LabelSlot (TagId r L) r) =
    L * (1 + (2^r + 2^r*2^r)) * (2*(Q.K+1) + (Q.K+1)*(2^r+1)) := by
  simp [LabelSlot,TagId,MemberIndex,Schedule.Index,Fintype.card_prod,Fintype.card_sum,mul_comm]

end PathPrinting.Forest.Search
