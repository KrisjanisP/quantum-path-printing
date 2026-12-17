module

public import PathPrinting.BallChoice
public import PathPrinting.BallBase
public import PathPrinting.Paid

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow
open scoped GraphFlow

variable {V : Type} [Fintype V]

abbrev Probe (V : Type) := SimpleGraph V → V → V → Paid ℝ

def inspect (G : SimpleGraph V) (x y z : V) (b A : ℕ) (γ J : ℝ)
    (c : V → ℝ) (probe : Probe V) : Paid (Check V) := by
  classical
  let dummy : Check V := ⟨z, false, 0, 0, 0⟩
  exact match explore G A (fun v => c v ≤ J^2) z (4*boundaryRadius b) with
    | none => Paid.ret dummy
    | some S =>
      if x ∈ S ∨ y ∈ S then Paid.ret dummy else
        Paid.seq (probe G x z) fun a =>
        Paid.seq (probe G y z) fun d =>
          let q : Check V := ⟨z, true, a, d, 0⟩
          if q.keep γ then
            Paid.send (probe (remove G z (coreRadius b)) x y)
              (fun score => { q with score := score })
          else Paid.ret q

theorem inspect_spec {G : SimpleGraph V} {x y z : V} {b A : ℕ}
    {γ J H ε τ δ : ℝ} {c : V → ℝ} {probe : Probe V}
    {e : G.edgeSet} (hz : z ∈ e.val) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hx : Paid.Meets (probe G x z)
      (fun a => ClockReuse.Ball G x z (16*H) → Accurate G x z H ε a) τ δ)
    (hy : Paid.Meets (probe G y z)
      (fun a => ClockReuse.Ball G x z (16*H) → Accurate G y z H ε a) τ δ)
    (hd : Paid.Meets (probe (remove G z (coreRadius b)) x y)
      (Accurate (remove G z (coreRadius b)) x y H ε) τ δ) :
    Paid.Meets (inspect G x y z b A γ J c probe)
      (fun q => q.Sound G x y b A γ H J ε c e) (3*τ) (3*δ) := by
  classical
  let R := 4*boundaryRadius b
  let fits := fun v => c v ≤ J^2
  have dummy_sound (hfail : explore G A fits z R = none ∨
      ∃ S, explore G A fits z R = some S ∧ (x ∈ S ∨ y ∈ S)) :
      (Check.mk z false 0 0 0).Sound G x y b A γ H J ε c e := by
    refine ⟨hz, by simp, ?_, by simp, by simp [Check.keep]⟩
    intro hc hf hn hm
    have he := explore_complete G A fits z R hc hf
    rcases hfail with h | ⟨S, hs, hmem⟩
    · rw [h] at he
      contradiction
    · rw [hs] at he
      have hS : S = vertices G z R := Option.some.inj he
      simp only [hS, mem_vertices] at hmem
      rcases hmem with h | h
      · exact (hn h.symm).elim
      · exact (hm h.symm).elim
  unfold inspect
  change Paid.Meets (match explore G A fits z R with
    | none => Paid.ret ⟨z, false, 0, 0, 0⟩
    | some S => if x ∈ S ∨ y ∈ S then Paid.ret ⟨z, false, 0, 0, 0⟩ else
      Paid.seq (probe G x z) fun a =>
      Paid.seq (probe G y z) fun d =>
        let q : Check V := ⟨z, true, a, d, 0⟩
        if q.keep γ then Paid.send (probe (remove G z (coreRadius b)) x y)
          (fun score => { q with score := score }) else Paid.ret q)
    _ _ _
  cases he : explore G A fits z R with
  | none =>
    exact Paid.ret_meets (dummy_sound (Or.inl he)) (by linarith) (by linarith)
  | some S =>
    by_cases hm : x ∈ S ∨ y ∈ S
    · simp only [ite_eq_left hm]
      exact Paid.ret_meets (dummy_sound (Or.inr ⟨S, he, hm⟩)) (by linarith) (by linarith)
    · simp only [ite_eq_right hm]
      have hs := explore_spec G A fits z R S he
      have hxn : ¬ near G x R z := by
        intro h
        apply hm
        left
        rw [hs.1, mem_vertices]
        exact h.symm
      have hyn : ¬ near G y R z := by
        intro h
        apply hm
        right
        rw [hs.1, mem_vertices]
        exact h.symm
      have sound (a d score : ℝ)
          (ha : ClockReuse.Ball G x z (16*H) → Accurate G x z H ε a)
          (hb : ClockReuse.Ball G x z (16*H) → Accurate G y z H ε d)
          (hc : (Check.mk z true a d score).keep γ →
            Accurate (remove G z (coreRadius b)) x y H ε score) :
          (Check.mk z true a d score).Sound G x y b A γ H J ε c e := by
        refine ⟨hz, ?_, ?_, ?_, hc⟩
        · intro _
          exact ⟨by simpa [hs.1] using hs.2, hxn, hyn⟩
        · simp
        · intro _ h
          exact ⟨ha h, hb h⟩
      have hh : Paid.Meets
          (Paid.seq (probe G x z) fun a =>
            Paid.seq (probe G y z) fun d =>
              let q : Check V := ⟨z, true, a, d, 0⟩
              if q.keep γ then Paid.send (probe (remove G z (coreRadius b)) x y)
                (fun score => { q with score := score }) else Paid.ret q)
          (fun q => q.Sound G x y b A γ H J ε c e) (τ+(τ+τ)) (δ+(δ+δ)) := by
        apply hx.seq (by linarith)
        intro a ha
        apply hy.seq hδ
        intro d hb
        dsimp only
        by_cases hk : (Check.mk z true a d 0).keep γ
        · rw [ite_eq_left hk]
          exact hd.send (fun score hscore => sound a d score ha hb (fun _ => hscore))
        · rw [ite_eq_right hk]
          exact Paid.ret_meets (sound a d 0 ha hb (fun h => (hk h).elim)) hτ hδ
      exact hh.weaken (fun _ h => h) (by linarith) (by linarith)

end PathPrinting.Balls
