module

public import PathPrinting.SortFresh
public import PathPrinting.PayPower

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Paid Ten

variable {V I S : Type} [Fintype V] (G D : SimpleGraph V) (x y : V)
  (R : Rules) (c : V → ℕ)

def Dial.countedLight (C : Dial V) (D : SimpleGraph V) (x y : V) (R : Rules) (b : Batch) :=
  (C.orderedRow D x y b.K b.count (b.keep R) b.drawPrice).seq fun z =>
    let bnd := Board.decode z.2.1
    (collect b.count (C.trial D x y R bnd.2 b bnd.1 z.1)).send (firstPass b.count)

theorem Dial.countedLight_eq (C : Dial V) (hp : 0 < C.P.shots) (b : Batch) :
    C.countedLight D x y R b = C.light D x y R b := by
  rw [light,← C.orderedRow_eq hp,seq_send]
  rfl

variable [DecidableEq V] (read : Fetch V I) (r : Runner V I S)

/-- Use the counted retention and keep only the integer threshold
for fresh admission. The clock setting is shared across both stages. -/
def Kit.counted (A : Kit) (L : ℕ) (grant : A.Setting → Paid ℕ) :=
  (A.prepare G c x y).seq fun z =>
    let C := A.dial c z.1 z.2
    (C.countedLight D x y R (A.batch z.1)).seq fun
      | some a => ret (some a)
      | none => (grant z).seq fun m =>
        C.countedChoice D x y R (A.batch z.1) L (r.attempt D read x y A.b.n m)

theorem Kit.counted_eq (A : Kit) {L : ℕ} (hp : 0 < A.P.shots)
    (hl : 0 < L) (he : A.P.θ = 1/(L:ℝ)) (grant : A.Setting → Paid ℕ) :
    A.counted G D x y R c read r L grant = A.online G D c x y R read r grant := by
  rw [counted,online,assess,seq_assoc]
  congr 1
  funext z
  let C := A.dial c z.1 z.2
  dsimp only
  rw [Dial.countedLight_eq D x y R C hp,seq_send]
  congr 1
  funext u
  cases u with
  | some => rfl
  | none =>
    dsimp only
    congr 1
    funext m
    exact C.countedChoice_eq D x y R _ hp hl he _

variable {R} {g n : ℕ} {β α : ℝ}

/-- The public ordinary sensor has exactly the reciprocal integer
tolerance used by the inclusive comparison. No good event is required. -/
theorem Ten.Public.counted (h : Public R g n β α)
    (grant : (driver R g n).A.Setting → Paid ℕ) :
    let A := (driver R g n).A
    A.counted G D x y R c read r (256*size n^80) grant =
      A.online G D c x y R read r grant := by
  intro A
  have hs : 0 < size n := by
    have : 1024 ≤ size n := by exact_mod_cast h.window.large
    omega
  apply Kit.counted_eq _ _ _ _ _ _ _ _ _
  · exact pow_pos hs 200
  · positivity
  · change (1:ℝ)/256/(size n:ℝ)^80 = _
    push_cast
    rw [← div_mul_eq_div_div]

end PathPrinting.Electrical
