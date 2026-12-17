module

public import PathPrinting.LabelFamily
public import PathPrinting.ClockCost

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

open Schedule

variable {V I : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def slotPrice {r : ℕ} (n : ℕ) : MemberIndex Q.K r → ℕ
  | .inl a => n*steps (ComponentTest.atClock a) 11
  | .inr (i,_) => n*steps (4*tick i) 11

inductive Reads (I : Type) (r n : ℕ) :
    {A : Type} → (Q.Reports I r → A) → (Q.Reports I r → ℕ) → Prop where
  | pure {A : Type} (a : A) : Reads I r n (fun _ => a) (fun _ => 0)
  | test (i : I) (j : MemberIndex Q.K r) :
      Reads I r n (fun e => e (i,j)) (fun _ => Q.slotPrice n j)
  | bind {A B : Type} {f : Q.Reports I r → A} {c : Q.Reports I r → ℕ}
      (g : A → Q.Reports I r → B) (d : A → Q.Reports I r → ℕ)
      (h : Reads I r n f c) (hg : ∀ a, Reads I r n (g a) (d a)) :
      Reads I r n (fun e => g (f e) e) (fun e => c e + d (f e) e)
  | weaken {A : Type} {f : Q.Reports I r → A} {c d : Q.Reports I r → ℕ}
      (h : Reads I r n f c) (hle : ∀ e, c e ≤ d e) : Reads I r n f d

def fake {r : ℕ} (a : I) (e : Q.Reports I r) : Q.Observations 0 :=
  fun t => match t.2 with
    | .inl i => e (a,.inl i)
    | .inr _ => 0

private lemma read_scan (r n : ℕ) (a : I) (j fuel : ℕ) :
    Q.Reads I r n (fun e => Q.scanClock (Q.fake a e) j fuel)
      (fun e => Q.scanCharge n (Q.fake a e) j fuel) := by
  induction fuel generalizing j with
  | zero => exact Reads.pure none
  | succ fuel ih =>
    by_cases hj : j ≤ Q.K
    · let i : Q.Clock := ⟨j,Nat.lt_succ_of_le hj⟩
      simp only [scanClock, scanCharge, dite_eq_left hj]
      exact Reads.bind (Q := Q) (I := I) (r := r) (n := n)
        (fun v e => if v ≤ 1/128 then some i else Q.scanClock (Q.fake a e) (j+1) fuel)
        (fun v e => if v ≤ 1/128 then 0 else Q.scanCharge n (Q.fake a e) (j+1) fuel)
        (Reads.test a (.inl (i,false))) (by
          intro v
          by_cases h : v ≤ 1/128
          · simp only [ite_eq_left h]
            exact Reads.pure _
          · simp only [ite_eq_right h]
            exact ih _)
    · simp only [scanClock, scanCharge, dite_eq_right hj]
      exact Reads.pure _

theorem read_stop (r n : ℕ) (a : I) :
    Q.Reads I r n (fun e => first (fun t => e (a,.inl t)) (1/128))
      (fun e => prefixCost n
        (Q.endIndex (first (fun t => e (a,.inl t)) (1/128))+1)) := by
  have h (e : Q.Reports I r) :=
    Q.scan_spec n (Q.fake a e) 0 (Q.K+1) (by omega) (by simp)
  have hc : (fun (e : Q.Reports I r) => Q.scanCharge n (Q.fake a e) 0 (Q.K+1)) =
      fun e => prefixCost n (Q.endIndex (first (fun t => e (a,.inl t)) (1/128))+1) := by
    funext e
    simpa [prefixCost, stop, slice, fake] using (h e).2
  have hs : (fun (e : Q.Reports I r) => Q.scanClock (Q.fake a e) 0 (Q.K+1)) =
      fun e => first (fun t => e (a,.inl t)) (1/128) := by
    funext e
    simpa [stop, slice, fake] using (h e).1
  rw [← hc, ← hs]
  exact Q.read_scan r n a 0 (Q.K+1)

end PathPrinting.Forest.Search
