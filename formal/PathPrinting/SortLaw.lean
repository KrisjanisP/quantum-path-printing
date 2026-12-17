module

public import PathPrinting.SortApply
public import PathPrinting.SortProbe
public import PathPrinting.LightRow
public import PathPrinting.AdmitStage

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid SimpleGraph

variable {V : Type} [Fintype V] {G D : SimpleGraph V} (C : Dial V)

theorem bypassCounts_with {Q : Pricing} {L : ℕ} (ht : C.Tickets Q D L)
    (K : ℕ) (hk : K ≤ L) {n : ℕ} (d : Fin n → Option D.edgeSet) :
    Builds Q (C.bypassCounts D K d) := by
  apply Builds.collect
  intro a
  apply Builds.collect
  intro j
  cases d a with
  | none => exact Builds.ret _ _
  | some e =>
    exact C.countProbe_with (ht.deleted e) _ _ j.val ((Nat.le_of_lt_succ j.isLt).trans hk)

theorem bypassCounts_code (hd : D ≤ G) (K : ℕ) {n : ℕ} (d : Fin n → Option D.edgeSet) :
    Builds (Shot G C.c) (C.bypassCounts D K d) :=
  C.bypassCounts_with (C.tickets hd K) K le_rfl d

theorem scoreCounts_with {Q : Pricing} {L : ℕ} (ht : C.Tickets Q D L)
    (x y : V) (q : ℕ) (hq : q ≤ L) {n : ℕ}
    (d : Fin n → Option D.edgeSet) :
    Builds Q (C.scoreCounts D x y (2^q) d) := by
  apply Builds.collect
  intro i
  cases d i with
  | none => exact Builds.ret _ _
  | some e => exact C.countProbe_with (ht.deleted e) x y q hq

theorem scoreCounts_code (hd : D ≤ G) (x y : V) (q : ℕ) {n : ℕ}
    (d : Fin n → Option D.edgeSet) :
    Builds (Shot G C.c) (C.scoreCounts D x y (2^q) d) :=
  C.scoreCounts_with (C.tickets hd q) x y q le_rfl d

/-- Integer results and number of comparisons. The comparison count
is a separate observation; it is not part of the measurement debit. -/
def orderedRow (D : SimpleGraph V) (x y : V) (K n k fee : ℕ) :=
  (C.row D x y K n fee).seq fun d =>
    (C.bypassCounts D K d).send fun z => (d,Board.retainCounts d k z)

def orderedCut (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch) :=
  (C.row D x y b.K b.count b.drawPrice).seq fun d =>
    (C.scoreCounts D x y (2^b.K) d).send (Board.rankCounts d (b.keep R))

theorem orderedRow_eq (hp : 0 < C.P.shots) (D : SimpleGraph V) (x y : V) (K n k fee : ℕ) :
    (C.orderedRow D x y K n k fee).send (fun z => (z.1,Board.decode z.2.1)) =
      C.selection D x y K n k fee := by
  rw [orderedRow,selection,send_seq]
  congr 1
  funext d
  rw [← C.bypassCounts_eq,send_send,send_send]
  congr 1
  funext z
  exact congrArg (Prod.mk d) (Board.retainCounts_eq d k hp z)

theorem orderedCut_eq (hp : 0 < C.P.shots) (D : SimpleGraph V) (x y : V) (R : Rules)
    (b : Batch) :
    (C.orderedCut D x y R b).send (fun z => z.1.map (fun v => (v:ℝ)/C.P.shots)) =
      C.cut D x y R b := by
  rw [orderedCut,cut,send_seq]
  congr 1
  funext d
  rw [← C.scoreCounts_eq,send_send,send_send]
  congr 1
  exact funext (Board.rankCounts_eq d (b.keep R) hp)

theorem orderedRow_bound (D : SimpleGraph V) (x y : V) (K n k fee : ℕ) :
    ∀ z ∈ (C.orderedRow D x y K n k fee).support,
      z.1.2.1.2 ≤ K+2 ∧ 2*z.1.2.2 ≤ n*(n-1) := by
  intro z hz
  obtain ⟨⟨d,t⟩,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨⟨a,_⟩,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact Board.retainCounts_bound d k a

theorem orderedCut_bound (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch) :
    ∀ z ∈ (C.orderedCut D x y R b).support,
      (∀ v ∈ z.1.1, v ≤ C.P.shots) ∧ 2*z.1.2 ≤ b.count*(b.count-1) := by
  intro z hz
  obtain ⟨⟨d,t⟩,_,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨⟨a,_⟩,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact Board.rankCounts_bound d _ a

end PathPrinting.Electrical.Dial
