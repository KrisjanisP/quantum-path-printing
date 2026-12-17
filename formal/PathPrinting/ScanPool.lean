module

public import PathPrinting.ScanDepth
public import PathPrinting.SingleFirst

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Dialogue

variable {Ω A B I : Type} {q : Menu Ω} {F : ∀ i, Finset (q.Answer i)}
  {M N : ℕ}

theorem FitsSize.finite_bind [Fintype A] {t : Dialogue q A} {k : A → Dialogue q B}
    (h : FitsSize F t M) (hk : ∀ a, FitsSize F (k a) N) :
    FitsSize F (t.bind k) (M + Fintype.card A * N) := by
  obtain ⟨W,hw,hf⟩ := pool_family hk
  exact (h.bind hf).mono (Nat.add_le_add_left hw _)

def leaves (q : Menu Ω) (A : Type) [Fintype A] : Finset (Dialogue q A) :=
  Finset.univ.image Dialogue.stop

theorem leaves_card [Fintype A] : (leaves q A).card ≤ Fintype.card A :=
  Finset.card_image_le

theorem in_leaves [Fintype A] {U : Finset (Dialogue q A)} (a : A) :
    FitsPool F (leaves q A ∪ U) (.stop a) := by
  simp [FitsPool,leaves]

/-- Every member of a family uses the same continuation. Count that
continuation pool only once, even when many inputs reach the same tail. -/
theorem bind_family [Fintype I] {t : I → Dialogue q A} {k : A → Dialogue q B}
    {W : Finset (Dialogue q B)} (h : ∀ i, FitsSize F (t i) M)
    (hk : ∀ a, FitsPool F W (k a)) :
    ∃ U, U.card ≤ Fintype.card I * M + W.card ∧
      ∀ i, FitsPool F U ((t i).bind k) := by
  obtain ⟨U,hu,hf⟩ := pool_family h
  refine ⟨_,?_,fun i => (hf i).bind hk⟩
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hu) _)

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Search

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (F : ∀ a, Finset ((Q.edgeMenu n k).Answer a)) {B : ℕ}
  (hb : ∀ a, (F a).card ≤ B) (i : Q.Clock) (f : Fin (rounds V)) (j : Q.Scale)
  (x y : V)

def retrySize (B r : ℕ) := 1 + r * ((B+1)^6 + Fintype.card (Option (V × V)))

include hb in
theorem retry_size (s r : ℕ) :
    FitsSize F (Q.retryScan n k i f j x y s r) (retrySize (V := V) B r) := by
  induction r generalizing s with
  | zero => simpa [retrySize,retryScan] using FitsSize.stop F (none : Option (V × V))
  | succ r ih =>
    rw [retryScan]
    split
    · rename_i h
      obtain ⟨U,hU,hu⟩ := ih (s+1)
      let W := leaves (Q.edgeMenu n k) (Option (V × V)) ∪ U
      have hw : W.card ≤ Fintype.card (Option (V × V)) + retrySize (V := V) B r :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add leaves_card hU)
      apply FitsSize.mono (N := (B+1)^6 + W.card)
      · apply ((Q.draw_depth n k i f j x y ⟨s,h⟩).size hb).bind (W := W)
        rintro (_|uv)
        · exact hu.mono Finset.subset_union_right
        · exact in_leaves _
      · unfold retrySize at *
        rw [Nat.succ_mul]
        omega
    · exact (FitsSize.stop F _).mono (Nat.le_add_right _ _)

def splitSize (B : ℕ) := 2*(Q.b+2)+1 + Fintype.card Q.Scale * retrySize (V := V) B k

include hb in
theorem split_size :
    FitsSize F (Q.splitScan n k i f x y) (Q.splitSize k B) :=
  (Q.climb_size n k i f x y F).finite_bind fun j => Q.retry_size n k F hb i f j x y 0 k

theorem decide_depth (z : Option (V × V)) :
    Depth (Q.decideSplit n k i f x y z) 1 := by
  rcases z with _|⟨u,v⟩
  · trivial
  rw [decideSplit]
  apply (Q.hit_depth n k i f true x u).bind (e := 0)
  intro l
  split
  · trivial
  split <;> trivial

def roundSize (B : ℕ) :=
  (B+1)^1 + Fintype.card Bool * (Q.splitSize k B +
    Fintype.card (Option (V × V)) * (B+1)^1)

include hb in
theorem round_size :
    FitsSize F (Q.roundScan n k i f x y) (Q.roundSize k B) := by
  rw [roundScan,roundSize]
  apply ((Q.hit_depth n k i f false x y).size hb).finite_bind
  intro b
  split
  · exact (Q.split_size n k F hb i f x y).finite_bind fun z =>
      (Q.decide_depth n k i f x y z).size hb
  · apply (FitsSize.stop F _).mono
    unfold splitSize
    omega

def driveSize (B l : ℕ) :=
  1 + l * (Fintype.card (V × V) * Q.roundSize k B + Fintype.card (Option (V × V)))

include hb in
/-- A joint pool over all starts prevents an exponential factor in the
number of bisections. The tail of a round is indexed only by its new pair. -/
theorem drive_pool (l : ℕ) :
    ∃ U, U.card ≤ Q.driveSize k B l ∧
      ∀ x y, FitsPool F U (Q.driveScan n k i l x y) := by
  induction l with
  | zero =>
    obtain ⟨U,hU,hu⟩ := FitsSize.stop F (none : Option (V × V))
    exact ⟨U,by simpa [driveSize] using hU,fun _ _ => hu⟩
  | succ l ih =>
    by_cases h : l < rounds V
    · obtain ⟨U,hU,hu⟩ := ih
      let W := leaves (Q.edgeMenu n k) (Option (V × V)) ∪ U
      let cont : MovePair V → Q.Scan n k (Option (V × V)) := fun z =>
        match z with
        | none => .stop none
        | some (true,u,v) => .stop (some (u,v))
        | some (false,u,v) => Q.driveScan n k i l u v
      have hc : ∀ z, FitsPool F W (cont z) := by
        rintro (_|⟨_|_,u,v⟩)
        · exact in_leaves _
        · exact (hu u v).mono Finset.subset_union_right
        · exact in_leaves _
      have hw : W.card ≤ Fintype.card (Option (V × V)) + Q.driveSize k B l :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add leaves_card hU)
      obtain ⟨T,ht,ht'⟩ := bind_family (fun xy : V × V =>
        Q.round_size n k F hb i ⟨l,h⟩ xy.1 xy.2) hc
      refine ⟨T,?_,fun x y => ?_⟩
      · unfold driveSize at *
        rw [Nat.succ_mul]
        omega
      · rw [driveScan,dite_eq_left h]
        exact ht' (x,y)
    · obtain ⟨U,hU,hu⟩ := FitsSize.stop F (none : Option (V × V))
      refine ⟨U,hU.trans (Nat.le_add_right _ _),fun x y => ?_⟩
      rw [driveScan,dite_eq_right h]
      exact hu

theorem clock_size (s r : ℕ) :
    FitsSize F (Q.clockScan n k s r) (2*r + 1) := by
  induction r generalizing s with
  | zero => simpa [clockScan] using FitsSize.stop F (none : Option Q.Clock)
  | succ r ih =>
    by_cases h : s ≤ Q.K
    · obtain ⟨U,hU,hu⟩ := ih (s+1)
      let j : Q.Clock := ⟨s,Nat.lt_succ_of_le h⟩
      let t := Q.clockScan n k s (r+1)
      refine ⟨insert t (insert (.stop (some j)) U),?_,?_⟩
      · have := Finset.card_insert_le t (insert (.stop (some j)) U)
        have := Finset.card_insert_le (.stop (some j)) U
        omega
      · simp only [t,clockScan,dite_eq_left h,FitsPool]
        refine ⟨Finset.mem_insert_self _ _,fun _ _ => ?_⟩
        split
        · simp [FitsPool,j]
        · exact hu.mono (by intro a ha; simp [ha])
    · rw [clockScan,dite_eq_right h]
      exact (FitsSize.stop F _).mono (by omega)

def scanSize (B : ℕ) := 2*(Q.K+1)+1 + Fintype.card (Option Q.Clock) *
  (Q.driveSize k B (rounds V) + Fintype.card (Option (V × V)) * 1)

include hb in
theorem firstScan_size :
    FitsSize F (Q.firstScan n k x y) (Q.scanSize k B) := by
  rw [firstScan,scanSize]
  apply (Q.clock_size n k F 0 _).finite_bind
  rintro (_|i)
  · apply (FitsSize.stop F _).mono
    unfold driveSize
    omega
  · obtain ⟨U,hU,hu⟩ := Q.drive_pool n k F hb i (rounds V)
    have h : FitsSize F (Q.driveScan n k i (rounds V) x y) (Q.driveSize k B (rounds V)) :=
      ⟨U,hU,hu x y⟩
    exact h.finite_bind fun z => FitsSize.stop F (some (i,z))

end PathPrinting.Forest.Search
