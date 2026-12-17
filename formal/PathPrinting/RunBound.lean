module

public import PathPrinting.Timeline
public import PathPrinting.MemoryCap
public import PathPrinting.RunCost

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash Direction CutPlan
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {s t : V} {c : V → ℕ} {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L}
  {f : V ↪ Bits r} {τ : Fin L → Seed r} {B m : ℕ} {write : Bool}
  {b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}

def memory (n a : ℕ) : Limits :=
  ⟨3*baseLog n,frameWidth n,(612+3*(10+2*(a+7)))*Nat.clog 2 n⟩

/-- Every actual transition of a good run passes the image-size and
decoding checks. This includes the arrival at a blocked entrance. -/
theorem run_bounded (q : G.Walk s t) (hq : q.IsPath) (T a : ℕ)
    (hu : T ≤ 8*q.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (hv : (scheme q T a).Valid) :
    let n := Fintype.card V
    let Q := scheme q T a
    let r := width n
    let L := SeedWalk.trials (confidence n a)
    ∀ {σ : Q.Seeds} {f : V ↪ Bits r} {τ : Fin L → Seed r} {R : Answers V r L},
      R.Correct σ f c τ → Q.rootOK σ → Q.Safe σ → Q.h Q.m = 1 →
      Q.Tagged σ f c τ →
      ∀ {B write b m out ts},
        (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts ↔
          (R.calls σ f).Bounded (memory n a) B write (Q.start r L) 0 b m out ts := by
  intro n Q r L σ f τ R hR hr hs hm ht B write b m out ts
  refine ⟨fun h => h.bound _ ?_,fun h => h.erase _⟩
  intro u k o us pref
  have fits := run_space q hq T a hu hn hc hw hv hR hr hs hm ht pref []
  simpa only [Control.Fits,Control.image,memory,List.append_nil] using fits

namespace CutPlan

omit [Fintype V] in
private theorem num_visits (hQ : Q.Valid) (ts : List (ℕ × V))
    (hi : ∀ a ∈ ts, a.1 ≤ Q.m) : ts.length ≤ Calls.charge Q ts := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have h := ih (fun z hz => hi z (by simp [hz]))
    have hh := Nat.mul_pos (Nat.pow_pos (show 0 < Q.N from lt_of_lt_of_le (by decide) hQ.base)
      (n := 6)) (Q.h_pos hQ a.1 (hi a (by simp)))
    simp only [Calls.charge,List.length_cons,List.map_cons,List.sum_cons,H] at h ⊢
    omega

theorem Answers.Correct.steps (hR : R.Correct σ f c τ)
    (hQ : Q.Valid) (hr : Q.rootOK σ) (hs : Q.Safe σ) (hm : Q.h Q.m = 1)
    (hc : ∀ z, 1 ≤ c z) (ht : Q.Tagged σ f c τ)
    (h : (R.calls σ f).Guarded B write (Q.start r L) 0 b m out ts) :
    let C := R.calls σ f
    let u := C.trace (Calls.duration (Q.start r L) b ts) (Q.start r L)
    u.length + Calls.potential b = 2*ts.length ∧
      ts.length ≤ (Q.m+1)*Fintype.card V ∧ ts.length ≤ m ∧ m ≤ B ∧
      ∀ a ∈ b.frames, 0 < a.remaining := by
  intro C u
  obtain ⟨_,_,⟨o,reg⟩,_,_,_,sp,hcost,hb⟩ := hR.journal hQ hr hs hm hc ht h
  obtain ⟨_,_,full,_,_,hv,_⟩ := (hR.exact hQ hr hc ht).regular hQ hr hs hm
  have hpre := (reg.run.prefix full (by simp [stop,Calls.step]) rfl).2.1
  refine ⟨?_,hpre.length_le.trans hv.length_le,?_,hb,sp.positive⟩
  · simpa only [u,C,Calls.potential,start,List.length_nil,add_zero] using reg.run.trace_length
  · rw [← hcost]
    exact num_visits hQ ts (fun a ha => (hv.inside _ (hpre.subset ha)).2.1)

end CutPlan
end PathPrinting.Forest
