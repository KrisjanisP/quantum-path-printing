module

public import PathPrinting.ContestLimit
public import PathPrinting.OrientSuccess

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Paid

variable {V I S : Type} [DecidableEq V] [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {R : Rules} {T Z ζ W B ε : ℝ} {A : Kit}
  {read : Fetch V I} {c : V → ℕ} {r : Runner V I S} {grant : A.Setting → Paid ℕ}

def dryRisk (A : Kit) (ε : ℝ) := ε/(6*((A.b.count:ℝ)+1))

theorem dry_total (A : Kit) (he : 0 < ε) :
    0 ≤ A.dryRisk ε ∧ A.b.count*(A.dryRisk ε+A.dryRisk ε) ≤ ε/3 := by
  have hpos : 0 < A.dryRisk ε := by unfold dryRisk; positivity
  have heq : A.dryRisk ε * (6*((A.b.count:ℝ)+1)) = ε := by
    unfold dryRisk
    field_simp
  exact ⟨hpos.le,by linarith⟩

def racePrice (A : Kit) (T W B : ℝ) := A.inspectPrice T + (W+A.b.count*(B+B))

/-- The budget measurement is only needed on a good abstention branch.
It supplies a common ceiling B on the measured cap, and must fund every
required deletion. Neither quantity is learned from the hidden path. -/
def FundedAt (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (R : Rules) (p : D.Walk x y)
    (read : Fetch V I) (r : Runner V I S) (grant : A.Setting → Paid ℕ) (T Z ζ W B ε ρ : ℝ) :=
  lightRate R.q R.D R.ξ*p.length < (p.length:ℝ)-Z →
  ∀ z, A.Live G c p R T z →
    Meets (grant z) (fun m => (m:ℝ) ≤ B ∧ r.Required D read x y ζ m ρ) W (ε/3)

def Funded (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (R : Rules) (p : D.Walk x y)
    (read : Fetch V I) (r : Runner V I S) (grant : A.Setting → Paid ℕ) (T Z ζ W B ε : ℝ) :=
  A.FundedAt G c R p read r grant T Z ζ W B ε (A.dryRisk ε)

def race (A : Kit) (G D : SimpleGraph V) (c : V → ℕ) (x y : V) (R : Rules)
    (read : Fetch V I) (r : Runner V I S) (grant : A.Setting → Paid ℕ) :=
  (A.inspect G D c x y R).seq fun
    | (_,.inl s) => ret (some s)
    | (z,.inr d) => (grant z).seq fun m =>
        r.decideRow D read x y A.b.n m (fun i => Dial.survives (d i))

/-- Separate local inspection and calibration risk from the allowance ρ
for one required dry writer. Only the latter is multiplied by the batch. -/
theorem race_split {ρ : ℝ} (he : 0 < ε) (hρ : 0 ≤ ρ)
    (hz : ζ < 1) (hη : 5*ζ ≤ lightRate R.q R.D R.ξ)
    (hs : Represents D read) (hZ : IsResistance D x y Z)
    (hw : 0 ≤ W) (hb : 0 ≤ B)
    (hf : A.FundedAt G c R p read r grant T Z ζ W B ε ρ)
    (ha : Meets (A.inspect G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ A.Inspected p R Z ζ z.2) (A.inspectPrice T) (ε/3)) :
    Meets (A.race G D c x y R read r grant) (Chosen D x y R) (A.racePrice T W B)
      (ε/3 + (ε/3 + A.b.count*(ρ+ρ))) := by
  apply ha.seq (by positivity)
  rintro ⟨z, (s|d)⟩ ⟨hl,ho⟩
  · exact ret_meets ⟨s,rfl,p,hl.2.1.shortest,ho⟩ (by positivity) (by positivity)
  · obtain ⟨hg,a,had,hk⟩ := ho
    have hp := hl.2.1.shortest
    have hn : D.dist x y ≤ A.b.n := hp.symm.le.trans hl.2.2.size
    have hg' : Significant D x y ζ Z := by
      unfold Significant
      rw [← hp]
      exact (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)).trans_lt hg
    have hroster := Dial.roster_of_kept hp had hk
    apply (hf hg z hl).seq (by positivity)
    rintro m ⟨hm,hreq⟩
    exact (hreq.decides hs hn hρ hz hZ hg' hroster).weaken (fun _ hx => hx)
      (mul_le_mul_of_nonneg_left (add_le_add hm hm) (Nat.cast_nonneg _)) le_rfl

theorem race_meets (he : 0 < ε) (hz : ζ < 1) (hη : 5*ζ ≤ lightRate R.q R.D R.ξ)
    (hs : Represents D read) (hZ : IsResistance D x y Z)
    (hw : 0 ≤ W) (hb : 0 ≤ B)
    (hf : A.Funded G c R p read r grant T Z ζ W B ε)
    (ha : Meets (A.inspect G D c x y R)
      (fun z => A.Live G c p R T z.1 ∧ A.Inspected p R Z ζ z.2) (A.inspectPrice T) (ε/3)) :
    Meets (A.race G D c x y R read r grant) (Chosen D x y R) (A.racePrice T W B) ε := by
  obtain ⟨hδ,hδ'⟩ := A.dry_total he
  exact (race_split he hδ hz hη hs hZ hw hb hf ha).weaken (fun _ hx => hx) le_rfl
    (by linarith only [hδ'])

end PathPrinting.Electrical.Kit
