module

public import PathPrinting.LocalScan
public import PathPrinting.LocalCode
public import PathPrinting.LocalReplay

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

abbrev Move (Q : CutPlan G) (r L : ℕ) := Option (Q.Control r L × List V)

def descend (s : Stack r L) (A : Q.Stamps) (x : V) : Paid (Move Q r L) :=
  Paid.seq (D.boundary s A x) fun e =>
    Paid.seq (D.prepare s A x (lastOf Q.target e)) fun b =>
      Paid.send (D.chooseCode s A x e) fun a =>
        if 0 < b.2 ∧ b.2 ≤ 1 + Q.L*Q.N^16 then
          some (⟨.enter,⟨b.2,a⟩ :: s,b.1,x⟩,[])
        else none

def sibling (n : ℕ) (tag : Option (Code r L)) (s : Stack r L) (A : Q.Stamps) (x : V) :
    Paid (Move Q r L) :=
  Paid.seq (D.boundary s A x) fun e =>
    Paid.send (D.cross s A x (lastOf Q.target e)) fun o =>
      o.map fun p => (⟨.enter,⟨n+1,tag⟩ :: s,A,p.2⟩,[p.2])

/-- Every call draws the law for the current pin and the reconstructed
filter. No answers, reference path, log or past writes are inputs. -/
def step : Q.Control r L → Paid (Move Q r L)
  | ⟨.enter,s,A,x⟩ =>
    if s.length = Q.m then Paid.ret (some (⟨.back,s,A,x⟩,[]))
    else if s.length < Q.m then D.descend s A x
    else Paid.ret none
  | ⟨.back,[],_,_⟩ => Paid.ret none
  | ⟨.back,⟨0,_⟩ :: _,_,_⟩ => Paid.ret none
  | ⟨.back,⟨1,_⟩ :: s,A,x⟩ => Paid.ret (some (⟨.back,s,Q.rewind A s.length,x⟩,[]))
  | ⟨.back,⟨n+2,a⟩ :: s,A,x⟩ => D.sibling n a s A x

def stepCap := 2*D.cap + (Q.scanLimit*D.cap + (2+3*L)*D.cap)
def risk := ((Q.scanLimit:ℝ)+5)*D.δ

theorem step_cap (b : Q.Control r L) : Paid.Bound (D.step b) D.stepCap := by
  rcases b with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    rw [step]
    split
    · exact Paid.ret_bound _ _
    split
    · unfold descend stepCap
      apply Paid.Bound.seq (D.boundary_cap _ _ _)
      intro e
      apply Paid.Bound.seq (D.prepare_cap _ _ _ _)
      intro b
      apply Paid.Bound.send
      exact D.chooseCode_cap _ _ _ _
    · exact Paid.ret_bound _ _
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,s⟩
    · exact Paid.ret_bound _ _
    · exact Paid.ret_bound _ _
    · exact Paid.ret_bound _ _
    · rw [step,sibling]
      apply Paid.Bound.weaken (M := 2*D.cap + D.cap)
      · apply Paid.Bound.seq (D.boundary_cap _ _ _)
        intro e
        apply Paid.Bound.send
        exact D.cross_cap _ _ _ _
      · unfold stepCap
        rw [add_mul]
        omega

def Realizes (b : Q.Control r L) (y : Move Q r L) :=
  ∃ R : Answers V r L, R.Correct D.σ D.f D.c D.τ ∧
    (R.calls D.σ D.f).step b = y ∧
    (R.calls D.σ D.f).queryLoad D.σ D.c b = D.spec.queryLoad D.σ D.c b

variable {D} {s : Stack r L} {x : V}

theorem Ready.risk_nonneg (h : D.Ready) : 0 ≤ D.risk :=
  mul_nonneg (by positivity) h.risk.le

theorem Ready.descend (h : D.Ready) (hx : x ∈ Q.route.support) (hi : s.length < Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) :
    let b : Q.Control r L := ⟨.enter,s,Q.stamps D.σ x s.length,x⟩
    Paid.Meets (D.step b) (D.Realizes b)
      (D.rate * D.spec.queryLoad D.σ D.c b) D.risk := by
  let A := Q.stamps D.σ x s.length
  let b : Q.Control r L := ⟨.enter,s,A,x⟩
  let z := D.unit x s.length + ((3*L+1:ℕ):ℝ)*D.unit x (latest s)
  have hg : Paid.Meets (D.descend s A x) (D.Realizes b)
      (2*D.unit x (readLevel s) + (D.spec.scansUsed s A x * D.unit x s.length + z))
      (2*D.δ + (Q.scanLimit*D.δ + 3*D.δ)) := by
    unfold Meter.descend
    apply (h.boundary hx hi.le hs le_rfl h.correct).seq
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.risk.le) (mul_nonneg (by norm_num) h.risk.le))
    intro e he
    subst e
    apply (h.prepare hx hi.le hs).seq (mul_nonneg (by norm_num) h.risk.le)
    intro prep hp
    subst prep
    apply (h.chooseCode hx hi.le hs h.correct).send
    rintro a ⟨R,hr,ha⟩
    obtain ⟨_,heq,_,hm⟩ := hr.stable h.correct h.sound.valid h.sound.root hi.le hx hs le_rfl
    refine ⟨R,hr,?_,?_⟩
    · simp only [b,Calls.step,hi.ne,hi,↓reduceIte,A,heq,ha,spec]
      rfl
    · simp only [b,Calls.queryLoad,hi.ne,↓reduceIte,A,hm,spec]
  change Paid.Meets (D.step b) (D.Realizes b) _ _
  simp only [b,step,hi.ne,hi,↓reduceIte,Calls.queryLoad]
  apply hg.weaken (fun _ hz => hz)
  · have hm := mul_nonneg D.rate_nonneg (baseAt_nonneg D.σ D.c x (readLevel s))
    unfold z unit
    linarith
  · exact le_of_eq (by unfold Meter.risk; ring)

theorem Ready.sibling (h : D.Ready) (hx : x ∈ Q.route.support) (hi : s.length ≤ Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) (n : ℕ) (tag : Option (Code r L)) :
    let b : Q.Control r L := ⟨.back,⟨n+2,tag⟩ :: s,Q.stamps D.σ x (s.length+1),x⟩
    Paid.Meets (D.step b) (D.Realizes b)
      (D.rate * D.spec.queryLoad D.σ D.c b) D.risk := by
  let A := Q.stamps D.σ x (s.length+1)
  let b : Q.Control r L := ⟨.back,⟨n+2,tag⟩ :: s,A,x⟩
  have hg : Paid.Meets (D.sibling n tag s A x) (D.Realizes b)
      (2*D.unit x (readLevel s) + D.unit x s.length) (2*D.δ+D.δ) := by
    unfold Meter.sibling
    apply (h.boundary hx hi hs (Nat.le_succ _) h.correct).seq h.risk.le
    intro e he
    subst e
    apply (h.cross hx hi hs (Nat.le_succ _)).send
    rintro o rfl
    exact ⟨_,h.correct,rfl,rfl⟩
  exact hg.weaken (fun _ hz => hz)
    (le_of_eq (by simp only [Calls.queryLoad,unit]; ring))
    (by unfold Meter.risk; nlinarith [h.risk,mul_nonneg (Nat.cast_nonneg Q.scanLimit) h.risk.le])

end PathPrinting.Forest.CutPlan.Meter
