module

public import PathPrinting.SharedSelect
public import PathPrinting.RaceCursor
public import PathPrinting.GrantPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid SimpleGraph Ten

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {G D : SimpleGraph V}
  {R : Rules} {g n : ℕ} {β α : ℝ} (S : Socket G I) (c : V → ℕ) (h : Public R g n β α)

def writeJob {P : Inventory} {d k : ℕ} {T A : Type} {step : Scribe A T} {s : T}
    (u : Job P d k 0 (step s)) : Job P d k 0 (step.surcharge 1 s) :=
  (u.charge (fun z => match z with | .inr (some _,_) => 1 | _ => 0)).same (by
    unfold Scribe.surcharge
    congr 1
    funext z
    rcases z with ⟨_|⟨_|v,y⟩,i⟩ <;> rfl)

/-- The private writer passes its actual remaining fuel and accumulator.
The outer writer uses a zero marker, since its fuel belongs to `roll`.
Both the child channel and the grant are read back from the new strip. -/
def carrierJob {base : Fetch V I} (wire : Channel (stock S c (box R n)) base)
    (d : ℕ) (a : Fetch V I) (cur : Race.Cursor G base n (2*(driver R g n).depth) d D a)
    (fuel : Fin (Script.fuel d+2)) (bank : Verifier.Bank V n) (s : State V I d)
    (keys : Board.Control R := Board.Control.standard R) :
    Job (stock S c (box R n)) d (exchange n) 0
      ((carrier G c S.feed R g n d).writer D a s) := by
  induction d using Nat.strongRecOn generalizing D a bank with
  | ind d ih =>
    rw [carrier]
    dsimp only [runner]
    apply writeJob
    rcases s with ⟨_|⟨x,y⟩,l,hl⟩
    · exact Job.pure _
    simp only [step]
    split
    · exact Job.pure _
    next hxy =>
      split
      next he =>
        let j : Fin d := ⟨d-(l.length+1),by omega⟩
        let C := driver R g n
        let E := graph D l
        let r := carrier G c S.feed R g n j.val
        let b := access a l
        let parent : State V I d := ⟨some (x,y),l,hl⟩
        have hv : cur.cuts.edges.length + d ≤ (box R n).depth := cur.space.le.trans h.frame_depth
        let u : Reserve (box R n) G E C.A.P :=
          ⟨cur.cuts.stack l,by rw [Cuts.stack_length]; omega,Public.shot_room R g n⟩
        have hp : 0 < C.A.P.shots := (h.window.precise h.fixed.fit le_rfl 1).1.count
        apply Job.map
        apply C.A.carryJob (keys := keys) S u h.shot_range hp (clockRule R g n 1)
          (h.units_with_calls 0 0 1) hxy R c (256*size n^80)
          (C.issue G c x y) (coupons R g n G c x y) (payout n)
          (payout_law R g n G c x y) (h.couponJob S c x y (Nat.succ_pos _))
          (r.fitsCall E b x y C.A.b.n)
        intro z hz v cutoff left pair phase
        let p := Race.panel h z hz left.val left.isLt.le cutoff.val v
        let child := cur.push parent he fuel bank p pair phase
        let e := (Race.read pair.1).1.1
        let f := (Race.read pair.2).1.1
        let k := Race.edge pair phase
        have hf : 0 < r.fee := by unfold r; rw [carrier]; exact Nat.one_pos
        have hfuel : r.fuel = Script.fuel j.val := by unfold r; rw [carrier]; rfl
        have hgrant : child.grant = v := cur.push_grant parent he fuel bank p pair phase
        refine Job.same (r.attemptJob E b x y C.A.b.n (payoutWord n child.grant).toNat e f k j.isLt
          (Nat.succ_pos _) (child.channel wire) hf ?_ (scaledWord n child.grant).toNat ?_) ?_
        · intro i bank'
          exact ih j.val j.isLt (Runner.remove b k.val) child
            (i.castLE (by rw [hfuel])) bank'
        · rw [scaledWord_val,payoutWord_val]; rfl
        · rw [payoutWord_val,hgrant]
      · exact Job.pure _

def sourceWith (s t : V) (a : Fetch V I) (wire : Channel (stock S c (box R n)) a)
    (keys : Board.Control R := Board.Control.standard R)
    (u : Option (State V I (2*(driver R g n).depth))) :
    Job (stock S c (box R n)) (2*(driver R g n).depth) (exchange n) 0
      (stream S c s t a R g n u) := by
  cases u with
  | none =>
    simp only [stream,source,beginAt]
    let r := carrier G c S.feed R g n (2*(driver R g n).depth)
    refine ⟨.gap (exchange n) (.done (.inr (some s,some (r.start G s t)))),?_⟩
    simp only [Blueprint.erase,Timetable.flat,Recipe.bill,PMF.pure_map,mul_one,zero_add,r]
  | some u =>
    simp only [stream,source,beginAt,vertices]
    apply Job.map
    apply Job.map
    exact carrierJob S c h wire _ a (Race.Cursor.root G a n _) 0 none u keys

def sourceJob (s t : V) (a : Fetch V I) :=
  sourceWith S c h s t a (Channel.align S c (box R n) a)

include h in
theorem sourceJob_law (s t : V) (a : Fetch V I) (u : Option (State V I (2*(driver R g n).depth)))
    (i e : ℕ) (hi : i ≤ e) :
    ((sourceJob S c h s t a u).code.run i e).law =
      (stretch (exchange n) (stream S c s t a R g n u)).timeout (e-i) :=
  Job.run_law _ _ _ hi

end PathPrinting.Electrical.Spool
