module

public import PathPrinting.ShotCalibrate

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Settings
open Schedule Confidence Paid Electrical

variable {V I : Type} [Fintype V] {w : Bounds} {d k : ℕ}
  (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (H : ℕ)

abbrev Counted (P : Settings) := Fin (P.clocks+1) × Fin (P.shots+1)

def meanCount (a : Fin (P.shots+1)) := (a.val:ℝ) / P.shots

def rowCount (i : Index P.clocks) : Paid (Fin (P.shots+1)) :=
  (chargedRow (P.coin G c x y H i) P.shots (steps (tick i.1) P.bits)).send
    (fun z => ⟨hitsIn z,Nat.lt_succ_of_le (Job.hits_le z)⟩)

theorem rowCount_eq (i : Index P.clocks) :
    (P.rowCount G c x y H i).send P.meanCount =
      ticket (P.rowLaw G c x y H i) (P.readMenu.price i) := by
  change _ = ticket ((iidRow (P.coin G c x y H i) P.shots).map meanOf) (P.readMenu.price i)
  simp only [rowCount,send,chargedRow,meanCount,ticket,PMF.map_comp,Function.comp_def,
    meanOf_hits]
  rfl

def lastCount (i : Fin (P.clocks+1)) : Paid P.Counted :=
  (P.rowCount G c x y H (i,true)).seq fun a => ret (i,a)

def scanCounts (cut : Fin (P.shots+1)) : List (Fin (P.clocks+1)) → Paid P.Counted
  | [] => P.lastCount G c x y H (Fin.last P.clocks)
  | i::l => (P.rowCount G c x y H (i,false)).seq fun a =>
      if a ≤ cut then P.lastCount G c x y H i else scanCounts cut l

def countClock (cut : Fin (P.shots+1)) :=
  P.scanCounts G c x y H cut (List.finRange (P.clocks+1))

def Cutoff (cut : Fin (P.shots+1)) :=
  ∀ a : Fin (P.shots+1), a ≤ cut ↔ P.meanCount a ≤ P.θ/2

private def priceRead (t : Dialogue P.readMenu P.Reading) :=
  (t.paying (P.rowLaw G c x y H) (P := fun _ _ _ => True) (fun _ => trivial)
    (fun _ _ => 0)).law

private theorem priceRead_ask (i : Index P.clocks) (f : ℝ → Dialogue P.readMenu P.Reading) :
    P.priceRead G c x y H (.ask i f) =
      (P.rowCount G c x y H i).seq (fun a => P.priceRead G c x y H (f (P.meanCount a))) := by
  rw [← seq_send _ P.meanCount (fun z => P.priceRead G c x y H (f z)),P.rowCount_eq]
  erw [priceRead,Dialogue.paying,Recipe.law]
  congr 1
  funext a
  exact ret_seq () (fun _ => P.priceRead G c x y H (f a))

private def finishRead (o : Option (Fin (P.clocks+1))) : Dialogue P.readMenu P.Reading :=
  let i := o.getD (Fin.last P.clocks)
  .ask (i,true) fun a => .stop (i,a)

def reportCount (z : P.Counted) : P.Reading := (z.1,P.meanCount z.2)

private theorem lastCount_eq (o : Option (Fin (P.clocks+1))) :
    (P.lastCount G c x y H (o.getD (Fin.last P.clocks))).send P.reportCount =
      P.priceRead G c x y H (P.finishRead o) := by
  erw [lastCount,send_seq,finishRead,priceRead_ask]
  simp only [send_ret]
  rfl

/-- Compare counts throughout the scan. Even the last-clock fallback
obtains a fresh minus row, shared with the following scale test. -/
theorem countClock_eq (cut : Fin (P.shots+1)) (h : P.Cutoff cut) :
    (P.countClock G c x y H cut).send P.reportCount = P.calibrate G c x y H := by
  rw [← P.scan_law]
  suffices ∀ l, (P.scanCounts G c x y H cut l).send P.reportCount =
      P.priceRead G c x y H ((Dialogue.through (scanRead.test P) l).bind P.finishRead) from
    this _
  intro l
  induction l with
  | nil => exact P.lastCount_eq G c x y H none
  | cons i l ih =>
    have step :
        (Dialogue.through (scanRead.test P) (i::l)).bind P.finishRead =
          Dialogue.ask (i,false) (fun (b : ℝ) =>
            (if decide (b ≤ P.θ/2) then Dialogue.stop (some i)
              else Dialogue.through (scanRead.test P) l).bind P.finishRead) := rfl
    rw [scanCounts,send_seq,step]
    erw [P.priceRead_ask G c x y H (i,false)]
    congr 1
    funext a
    simp only [decide_eq_true_eq]
    by_cases ha : a ≤ cut
    · simp only [ha,(h a).mp ha,↓reduceIte,Dialogue.bind]
      exact P.lastCount_eq G c x y H (some i)
    · simp only [ha,mt (h a).mpr ha,↓reduceIte]
      exact ih

variable [Fintype I] {G : SimpleGraph V} (S : Socket G I) (room : w.Room P)
  (hk : 0 < k) {q : ℕ} (hq : q ≤ 5*w.N)

def rowCountJob (i : Index P.clocks) :
    Job (stock S c w) d k 0 (P.rowCount G c x y (2^q) i) := by
  let t : Permit w G G P q := ⟨Cuts.root G,Nat.zero_le _,room,hq⟩
  refine (Job.tallyJob (stock S c w) d hk (.inl ⟨.probe P G le_rfl x y q i,t⟩)
    P.shots (0 : Fin (P.shots+1)) (by simp)).same ?_
  rw [rowCount,chargedRow_collect]
  congr 1
  exact funext fun _ => Fin.ext (Nat.zero_add _)

def countedJob (cut : Fin (P.shots+1)) :
    Job (stock S c w) d k 0 (P.countClock G c x y (2^q) cut) := by
  let last (i : Fin (P.clocks+1)) : Job (stock S c w) d k 0
      (P.lastCount G c x y (2^q) i) :=
    (P.rowCountJob c x y S room hk hq (i,true)).seq (b := 0) (fun a => Job.pure (i,a))
  unfold countClock
  generalize List.finRange (P.clocks+1) = l
  induction l with
  | nil => exact last _
  | cons i l ih =>
    rw [scanCounts]
    apply (P.rowCountJob c x y S room hk hq (i,false)).seq (b := 0)
    intro a
    split
    · exact last i
    · exact ih

end PathPrinting.Balls.Settings
