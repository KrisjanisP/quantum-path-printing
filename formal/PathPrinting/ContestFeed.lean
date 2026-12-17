module

public import PathPrinting.VerifierCharge
public import PathPrinting.VerifierFold
public import PathPrinting.VerifierInput

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Paid Verifier

variable {V I S : Type} [DecidableEq V] {D F : SimpleGraph V} {x y : V}
  {read : Fetch V I} {e f : D.edgeSet} {n fuel m fee : ℕ}
  {step : Scribe (Arrow V I) S} {s : S}

/-- Local state only. The caller gets the two flags and length, or a
failure. Reserve the verification tariff on each writing tick. -/
def dry (step : Scribe (Arrow V I) S) (fuel : ℕ) (s : S) (m fee : ℕ)
    (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) : Paid (Option Slip) :=
  ((step.surcharge fee).consume (feed read e f n) fuel s m (start x)).send
    (fun z => z.bind (finish y))

def verify (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) :
    Option (Bool × List (Arrow V I)) → Option Slip
  | some (true,l) => finish y (l.foldl (feed read e f n) (start x))
  | _ => none

/-- Distributional connection to a complete run. The left side consumes
each write before the next tick and stops at the local deadline. -/
theorem dry_eq (step : Scribe (Arrow V I) S) (fuel : ℕ) (s : S) (m fee : ℕ)
    (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) :
    dry step fuel s m fee read x y e f n =
      (((step.surcharge fee).run fuel s).timeout m).send (verify read x y e f n) := by
  rw [dry,Scribe.consume_eq,← Scribe.limited_eq]
  simp only [send,PMF.map_comp]
  congr 1
  funext w
  rcases w with ⟨⟨(_|(_|_)),l⟩,c⟩ <;> rfl

theorem dry_bound (step : Scribe (Arrow V I) S) (fuel : ℕ) (s : S) (m fee : ℕ)
    (read : Fetch V I) (x y : V) (e f : Sym2 V) (n : ℕ) :
    Bound (dry step fuel s m fee read x y e f n) m :=
  (Scribe.consume_bound _ _ _ _ _ _).send _

theorem verify_sound (hr : Represents F read) (hd : F ≤ D)
    {w : Option (Bool × List (Arrow V I))} {r : Slip}
    (h : verify read x y e.val f.val n w = some r) :
    r.len ≤ n ∧ ValidSlip D x y e f r := by
  rcases w with _ | ⟨(_|_),l⟩
  · contradiction
  · contradiction
  exact ((valid_start D x e f n).fold
    (read := read) (fun u i v hi => hd ((hr u v).mpr ⟨i,hi⟩)) l).finish h

theorem dry_sound (hr : Represents F read) (hd : F ≤ D) {r : Slip} {j : ℕ}
    (h : (some r,j) ∈ (dry step fuel s m fee read x y e.val f.val n).support) :
    j ≤ m ∧ r.len ≤ n ∧ ValidSlip D x y e f r := by
  have hj := dry_bound _ _ _ _ _ _ _ _ _ _ _ _ h
  rw [dry_eq] at h
  obtain ⟨w,_,hw⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨hj,verify_sound hr hd (congrArg Prod.fst hw)⟩

end PathPrinting.Electrical
