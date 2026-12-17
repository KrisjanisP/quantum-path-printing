module

public import PathPrinting.FreshLoop

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial.Installed
open SimpleGraph GraphFlow Flow Confidence Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {L i : ℕ} {T B M : ℝ} {e : D.edgeSet}
  (h : C.Installed G p R L T) (hs : C.Precise R)
include h hs

theorem path_last (m : ℕ) (s : Option (Frame V))
    (hs' : stopped (go R B) (C.OnPath p R L u) True s) :
    (passageRate R.γ R.d)^2 ≤ chance (C.conclude D R B m s) (stillTrue p) := by
  have hc := hs.fit.cap
  cases s with
  | none =>
    have hn : none ∈ stillTrue p := by simp [stillTrue]
    rw [conclude,chance,PMF.toOuterMeasure_pure_apply]
    simpa [hn] using hc
  | some s =>
    obtain ⟨⟨a,b⟩,r⟩ := s
    obtain ⟨⟨l,hl,⟨A⟩⟩,hgo⟩ := hs'
    have hstop : r.hat ≤ R.D₀*B := by simpa [go] using hgo
    have hlast : LastStep p Unit R.γ R.d (a,b) (C.optional D R B m ((a,b),r)) := by
      rw [optional]
      split
      · rename_i hfinal
        obtain ⟨hw,hroom,hd⟩ := A.closing h hs hfinal.1 hfinal.2 hstop
        let W := A.sight h hs hl hw hroom hd m
        change LastStep _ _ _ _ _ W.law
        rw [Sight.law,guarded]
        split
        · rename_i hpass
          exact .jump hl W.bracket W.wide W.room W.resistance hpass.1 hpass.2
            hd hs.mass m () (fun _ => ())
        · exact .reject
      · exact .keep
    exact hlast.recover ⟨l,hl,A.positive⟩ hs.fit.depth.1.le hc

theorem step_last (hpr : Protected p (Search.net D) e R.D B R.ξ R.q M i) (hb : 1 ≤ B)
    (m : ℕ) (s : Option (Frame V)) (hs' : stopped (go R B) (C.OnStep p R L i B) False s) :
    miss (C.conclude D R B m s) (Ready p i R B) ≤ R.finalLoss C.err (R.tail m) := by
  cases s with
  | none => exact False.elim hs'
  | some s =>
    obtain ⟨⟨a,b⟩,r⟩ := s
    obtain ⟨⟨l,j,ht,⟨A⟩⟩,hgo⟩ := hs'
    have hstop : r.hat ≤ R.D₀*B := by simpa [go] using hgo
    have hb' : 0 < B := by linarith
    have hn : R.γ*l.length ≤ 2*r.hat := by linarith [A.lower,(A.accurate h hs).1]
    rw [conclude,optional]
    split
    · rename_i hfinal
      obtain ⟨hw,hroom,hd⟩ := A.closing h hs hfinal.1 hfinal.2 hstop
      let W := A.sight h hs ht.1 hw hroom hd m
      have hz : W.aimed j := (A.aim ht.2.1.1 ht.2.1.2.1).trans
        (A.controlled h hs hw hroom hd m).1
      exact W.finish ht hpr h.shortest hs.fit hb' h.err_nonneg hz rfl
        (hs.fit.stop_size hb'.le hn hstop)
    · rename_i hskip
      exact (miss_pure (ht.skip hs.fit hb'.le hn hstop hskip)).le.trans
        (hs.fit.finalLoss_nonneg h.err_nonneg (hs.fit.tail_nonneg m))

end PathPrinting.Electrical.Dial.Installed
