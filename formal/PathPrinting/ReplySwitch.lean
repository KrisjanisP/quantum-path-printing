module

public import PathPrinting.TagPatch
public import PathPrinting.Stable

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R D : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {B m : ℕ} {write : Bool}
  {b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}

/-- Structural good event for a single pass, before drawing its
component replies. No assumption on the full counter. -/
structure Sound (σ : Q.Seeds) (f : V ↪ Bits r) (c : V → ℕ) (τ : Fin L → Seed r) : Prop where
  valid : Q.Valid
  root : Q.rootOK σ
  safe : Q.Safe σ
  last : Q.h Q.m = 1
  positive : ∀ z, 1 ≤ c z
  tagged : Q.Tagged σ f c τ

namespace Answers

private theorem current (ok : Sound σ f c τ) (hR : R.Correct σ f c τ)
    (hD : D.Correct σ f c τ) (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let C := ((R.patch D b.visit).calls σ f)
    let E := D.calls σ f
    C.step b = E.step b ∧ C.queryLoad σ c b = E.queryLoad σ c b := by
  obtain ⟨hv,hr,hs,hm,hc,ht⟩ := ok
  obtain ⟨ha,hi,_,_,j,_,sp,_⟩ := hR.journal hv hr hs hm hc ht h
  have hx := (hR.next_row hv hr hs hm hc ht h).1
  have hP := hR.patch hD b.visit
  rcases b with ⟨ph,s,A,x⟩
  change A = Q.stamps σ x s.length at ha
  subst A
  change s.length ≤ Q.m at hi
  cases ph with
  | enter =>
    intro C E
    have held := sp.held j hR hv hr hc ht
    obtain ⟨he,hp,_,hmeter⟩ := hP.stable hD hv hr hi hx held le_rfl
    have hcode : C.code s (Q.stamps σ x s.length) x = E.code s (Q.stamps σ x s.length) x := by
      unfold Calls.code
      rw [show C.boundary s _ x = E.boundary s _ x from he]
      exact congrArg (Option.bind (E.boundary s _ x))
        (R.patch_attempt D [(s.length,x)] σ s _ x (by simp))
    constructor
    · simp only [Calls.step,hcode,show C.prepare s _ x = E.prepare s _ x from hp]
    · simp only [Calls.queryLoad, show C.scansUsed s _ x = E.scansUsed s _ x from hmeter]
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,t⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · have held := sp.pop.held j hR hv hr hc ht
      have hlen : t.length ≤ Q.m := (Nat.le_succ _).trans hi
      have he := (hP.stable hD hv hr hlen hx held (Nat.le_succ _)).2.2.1
      exact ⟨congrArg (Option.map (fun e : V × V =>
        ((⟨.enter,⟨n+1,tag⟩ :: t,Q.stamps σ x (t.length+1),e.2⟩ : Q.Control r L),[e.2]))) he,rfl⟩

/-- One new correct set of answers can drive the next transition,
including its charge and potential halt. A single correct completion
witnesses the old trace and the new operation together. -/
theorem Correct.switch (hR : R.Correct σ f c τ) (ok : Sound σ f c τ)
    (hD : D.Correct σ f c τ) (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let a := Q.start r L
    let C := R.calls σ f
    let E := D.calls σ f
    ∃ P : Answers V r L, P.Correct σ f c τ ∧
      let F := P.calls σ f
      F.Guarded B write a 0 b m out ts ∧
      F.trace (Calls.duration a b ts) a = C.trace (Calls.duration a b ts) a ∧
      F.totalLoad σ c a b ts = C.totalLoad σ c a b ts ∧
      F.guardStep B write b m = E.guardStep B write b m ∧
      F.queryLoad σ c b = E.queryLoad σ c b := by
  intro a C E
  have hf := (hR.next_row ok.valid ok.root ok.safe ok.last ok.positive ok.tagged h).2
  obtain ⟨hp,he,hl⟩ := patch_prefix D h hf c
  obtain ⟨hs,hq⟩ := current ok hR hD h
  exact ⟨_,hR.patch hD b.visit,hp,he,hl,by unfold Calls.guardStep; rw [hs],hq⟩

end Answers
end PathPrinting.Forest.CutPlan
