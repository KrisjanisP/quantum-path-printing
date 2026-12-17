module

public import PathPrinting.ShotCard
public import PathPrinting.ShotMonitor
public import PathPrinting.ShotRetry

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid Board

variable {V I : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V} (C : Dial V)

def loopCounts (D : SimpleGraph V) (R : Rules) (m n : ℕ) (x y u : V) {L : ℕ}
    (k : Gates C.P.shots L) :=
  monitored (C.poll D L u) (fun a => k.more a.2) (fun a => C.advance D R m (expand a)) n (x,y)

theorem loopCounts_eq (D : SimpleGraph V) (R : Rules) (B : ℝ) (m n : ℕ) (x y u : V)
    {L : ℕ} (hl : 2+C.K+C.g ≤ L) (k : Gates C.P.shots L) (hk : k = gates (switches C.P.shots L R B)) :
    (C.loopCounts D R m n x y u k).map (Option.map expand) = C.loop D R B m n x y u := by
  apply monitored_map unpack (C.poll_eq D hl u)
  · intro a
    rw [hk]
    apply Bool.eq_iff_iff.mpr
    simp only [gates,again_iff,go]
    exact decide_eq_true_iff.symm
  · intro a
    rfl

variable [Fintype I] {w : Bounds} (S : Socket G I) (r : Reserve w G D C.P)
  (hl : 4+C.K+C.g ≤ 5*w.N) (hp : 0 < C.P.shots)

/-- Carry an exponent and counts through the retry loop. Every such
state is admissible, including tuples outside the support of a survey. -/
def testBy (R : Rules) (B : ℝ) (m n : ℕ) (x y : V) (e : D.edgeSet) (u : V)
    (k : Gates C.P.shots (5*w.N)) (hk : k = gates (switches C.P.shots (5*w.N) R B)) :
    FixedRead (stock S C.c w) (testUnits C.K m n*C.stride) (C.test D R B m n x y e u) := by
  let t : FixedRead (stock S C.c w)
      ((surveyUnits C.K+Nat.clog 2 (n+1)*(jumpUnits m+surveyUnits C.K))*C.stride)
      (C.loopCounts D R m n x y u k) := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul (jumpUnits m)]
    exact FixedRead.monitoredIf (fun _ => True) (C.pollRead S r hl u) (fun _ _ => trivial)
      (step := fun a => C.advance D R m (expand a))
      (fun a _ => C.fireBy S r hp R B m k hk false a) (fun a => k.more a.2) n (x,y)
  rw [test,← C.loopCounts_eq D R B m n x y u (by omega) k hk,PMF.bind_map]
  dsimp only [testUnits]
  rw [Nat.add_mul,Nat.add_mul (_ + _) (jumpUnits m)]
  apply FixedRead.bind
  · apply t.bind
    rintro (_|a)
    · exact FixedRead.pure _ _ _
    · exact C.optionalBy S r hp R B m k hk a
  · rintro (_|s)
    · exact FixedRead.pure _ _ _
    · exact C.lastRead S r hl e u s

include r hl hp in
theorem testBy_law (R : Rules) (B : ℝ) (m n : ℕ) (x y : V) (e : D.edgeSet) (u : V)
    (k : Gates C.P.shots (5*w.N)) (hk : k = gates (switches C.P.shots (5*w.N) R B)) :
    (C.testBy S r hl hp R B m n x y e u k hk).job.code.flat.law =
      ticket (C.test D R B m n x y e u) (testUnits C.K m n*C.stride) :=
  FixedRead.law _

end PathPrinting.Electrical.Dial
