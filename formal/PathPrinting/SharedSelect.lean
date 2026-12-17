module

public import PathPrinting.SharedStage
public import PathPrinting.SharedDry
public import PathPrinting.ShotSeek

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open Paid SimpleGraph Dial

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G D : SimpleGraph V} {d k : ℕ}
  {w : Bounds} {x y : V} (S : Socket G I) (A : Kit)
  (v : Reserve w G D A.P) (ha : A.InRange w) (hp : 0 < A.P.shots) (rule : A.P.ClockRule)
  (hk : A.units + 2*A.b.count ≤ k) (hne : x ≠ y)
  (R : Rules) (c : V → ℕ) (L : ℕ) (grant : A.Setting → Paid ℕ)
  {J : Type} (draw : A.Setting → Paid J) (value : J → ℕ)
  (he : ∀ z, (draw z).send value = grant z)
  (hg : ∀ z : A.Setting, z.1 ≤ A.b.K → Job (stock S c w) d (k+1) 0 (draw z)) {call : ℕ → Backup D}
  (hf : ∀ m, FitsCall A.b.n (call m))
  (r : ∀ z : A.Setting, z.1 ≤ A.b.K → ∀ j : J, Fin (A.P.shots+1) → Fin A.b.count →
    Race.Child (stock S c w) d (k+1) A.b.n I (call (value j)))

/-- Finance the continuation with the actual preparation commands.
Only after abstention do we acquire the grant and start the contest. -/
def carryJob (keys : Board.Control R := Board.Control.standard R) :
    Job (stock S c w) d (k+1) 0 (A.carry G D x y R c S.feed L grant call) := by
  unfold carry
  apply Job.fund ((A.prepareJob S v.room ha c x y rule).billed d) (A.localCost c)
    (fun z => z.1 ≤ A.b.K) _ (fun z hz =>
      ⟨(A.prepare_debit G c x y hz).1,A.localCost_le hp hk G c x y z hz⟩) none
  intro z hz
  obtain ⟨hl,hb⟩ := ha.dial c z hz
  let C := A.dial c z.1 z.2
  let b := A.batch z.1
  unfold localCost
  apply (C.lightJob S v hp (Nat.succ_pos k) hne R b hl ((Nat.le_add_left _ _).trans hb) keys).seq
  rintro (_|a)
  · apply Job.cast (a := 0+C.choiceCost b) _ (zero_add _)
    rw [← he z,seq_send]
    apply (hg z hz).seq
    intro j
    exact C.choiceJob S v hp (Nat.succ_pos k) hne R b hb L (hf (value j)) (r z hz j) keys
  · exact Job.pure _

include v ha hp rule hk hne he hg hf r in
theorem carryJob_law (u e : ℕ) (ht : u ≤ e) :
    ((A.carryJob S v ha hp rule hk hne R c L grant draw value he hg hf r).code.run u e).law =
      (stretch (k+1) (A.carry G D x y R c S.feed L grant call)).timeout (e-u) :=
  Job.run_law _ u e ht

end PathPrinting.Electrical.Kit
