module

public import PathPrinting.ShotBalance
public import PathPrinting.ShotScan
public import PathPrinting.ShotReader

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Schedule Confidence Paid Electrical

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} {w : Bounds} {d k : ℕ}
  (P : Settings) (S : Socket G I) (room : w.Room P) (hk : 0 < k)
  (c : V → ℕ) (x y : V) (q : ℕ) (hq : q ≤ 5*w.N)

def rowLaw (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)
    (i : P.readMenu.Index) : PMF (P.readMenu.Answer i) :=
  (iidRow (P.coin G c x y H i) P.shots).map meanOf

/-- Every visit uses a fresh mean, including the final row if no clock
passes. Only visited rows are charged. -/
theorem scan_law (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ) :
    (P.scanRead.paying (P.rowLaw G c x y H) (P := fun _ _ _ => True)
      (fun _ => trivial) (fun _ _ => 0)).law = P.calibrate G c x y H := by
  rw [P.scanRead_once.paying_law_of_eq (P.sheet_fresh G c x y H) _ (P.rowLaw G c x y H) _
    (P.sheet_marginal G c x y H),P.calibrate_sheet]
  exact congrArg (P.sheet G c x y H).map (funext fun z => P.scanRead_spec (P.viewRows z))

/-- Replace each visited mean by an explicit sequence of permitted probes.
The helper pricing predicate of `scan_law` does not authorize any commands. -/
def calibrateJob : Job (stock S c w) d k 0 (P.calibrate G c x y (2^q)) := by
  let t : Permit w G G P q := ⟨Cuts.root G,Nat.zero_le _,room,hq⟩
  refine (Job.reader (P.rowLaw G c x y (2^q)) (Q := fun _ _ _ => True)
    (fun _ => trivial) ?_ P.scanRead).same (P.scan_law G c x y (2^q))
  intro i
  exact Job.meanJob (stock S c w) d hk (P.coin G c x y (2^q) i)
    (.inl ⟨.probe P G le_rfl x y q i,t⟩) P.shots

include room hk hq in
theorem calibrateJob_law (u e : ℕ) (hu : u ≤ e) :
    ((P.calibrateJob S room hk c x y q hq (d := d)).code.run u e).law =
      (stretch k (P.calibrate G c x y (2^q))).timeout (e-u) :=
  Job.run_law _ u e hu

end PathPrinting.Balls.Settings
