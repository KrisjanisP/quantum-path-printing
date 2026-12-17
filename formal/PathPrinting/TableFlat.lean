module

public import PathPrinting.TableWriter

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid PathPrinting.Balls.Stream

variable {V : Type} [LinearOrder V] {A R m : ℕ} {ask : Node V}

/-- While the table runs, reserve `slack` ticks for the writer and
four ticks per as-yet unspent unit. Only the continuations reached on
time need to agree. -/
theorem busy_eq (ha : Safe ask A R) (hp : Productive ask)
    {n : ℕ} {x y : V} {rest : Stack V}
    (hz : Plan m R (.call (n+1) x y :: rest)) {s : State V} (hs : Live A R m s)
    (f : Grid V → ℕ → Paid (Option Bool × List V)) {slack k d : ℕ}
    (hk : rank s + 1 + slack + 4*d ≤ k)
    (hf : ∀ g i, (g,i) ∈ (value ask s).support → i ≤ d →
      ∀ l, slack + 4*(d-i) ≤ l →
        (tick ask A R m).limited l (idle A R m (revise n x y rest g)) (d-i) = f g (d-i)) :
    (tick ask A R m).limited k (busy A R m (.call (n+1) x y :: rest) s) d =
      Scribe.silent (value ask s) d f := by
  induction k generalizing s d with
  | zero => omega
  | succ k ih =>
    cases ho : output s with
    | some g =>
      rw [skip_eq (tick_done hz hs ho),value_done ask ho,Scribe.silent_ret]
      have he := hf g 0 (by rw [value_done ask ho]; simp [ret]) (Nat.zero_le d)
      simp only [Nat.sub_zero] at he
      exact he k (by omega)
    | none =>
      rw [Scribe.limited_silent (tick_active hz hs ho),← value_step ask s,Scribe.silent_seq]
      apply Scribe.silent_congr
      intro t i ht hi
      have hr := hp.rank_step ho ht
      apply ih (hs.advance ha ht) (by omega)
      intro g j hg hj l hl
      have h : (g,i+j) ∈ (value ask s).support := by
        rw [← value_step ask s,seq]
        apply (PMF.mem_support_bind_iff _ _ _).mpr
        exact ⟨(t,i),ht,(PMF.mem_support_map_iff _ _ _).mpr ⟨(g,j),hg,rfl⟩⟩
      rw [Nat.sub_sub] at hl ⊢
      exact hf g _ h (by omega) l hl

theorem begin_call {n : ℕ} {x y : V} {rest : Stack V}
    (hz : Plan m R (.call (n+1) x y :: rest)) :
    let z := Command.call (n+1) x y :: rest
    tick ask A R m (idle A R m z) =
      ret (.inr (none,busy A R m z (.enter m {x} {y} []))) := by
  simp only [tick,idle,read_desk hz,busy]

/-- A completed old writer tick can use a start tick, the table's
initial rank, a finish tick, and four ticks per paid unit. The fuel
bound is additive over all tables, not a budget per call. -/
theorem tick_law (ha : Safe ask A R) (hp : Productive ask) (hA : 1 ≤ A)
    (hb : LeafBound ask m R) (hr : Scribe.Ranked (Stream.step ask m) List.length (R+2))
    {z : Stack V} (hz : Plan m R z) {k j d : ℕ}
    (hj : z.length + (R+2)*d < j) (hk : 3*j + 4*d ≤ k) :
    (tick ask A R m).limited k (idle A R m z) d =
      (Stream.step ask m).limited j z d := by
  induction j generalizing z k d with
  | zero => omega
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have next {v : Option V} {w : Stack V} {i : ℕ}
          (h : (.inr (v,w),i) ∈ (Stream.step ask m z).support) (hi : i ≤ d)
          (l : ℕ) (hl : 3*j + 4*(d-i) ≤ l) :
          (tick ask A R m).limited l (idle A R m w) (d-i) =
            (Stream.step ask m).limited j w (d-i) := by
        have h1 := hr _ _ _ _ h
        have h2 : (R+2)*d = (R+2)*i + (R+2)*(d-i) := by
          rw [← Nat.mul_add,Nat.add_sub_of_le hi]
        exact ih (hz.advance hb h) (by omega) hl
      cases z with
      | nil =>
        simp only [Scribe.limited,tick,idle,read_desk hz,Stream.step,ret,timeout,
          PMF.pure_map,Nat.zero_le,↓reduceIte,PMF.pure_bind]
      | cons c rest =>
        cases c with
        | write v =>
          have h : tick ask A R m (idle A R m (.write v :: rest)) =
              ret (.inr (some v,idle A R m rest)) := by simp only [tick,idle,read_desk hz]
          rw [return_eq h,return_eq (Stream.step.eq_2 _ _ _ _)]
          exact congrArg (fun q => Paid.send q (Scribe.keep (some v)))
            (next (i := 0) (v := some v) (w := rest) (by simp [Stream.step,ret])
              (Nat.zero_le d) k (by omega))
        | call n x y =>
          cases n with
          | zero =>
            have h : tick ask A R m (idle A R m (.call 0 x y :: rest)) =
                ret (.inr (none,idle A R m rest)) := by simp only [tick,idle,read_desk hz]
            rw [skip_eq h,skip_eq (Stream.step.eq_3 _ _ _ _ _)]
            exact next (i := 0) (v := none) (by simp [Stream.step,ret]) (Nat.zero_le d) k (by omega)
          | succ n =>
            rw [skip_eq (begin_call hz),Scribe.limited_silent (call_eq ask m n x y rest),
              ← value_start ask m {x} {y}]
            apply busy_eq ha hp hz (Live.start (by simpa using hA) (by simpa using hA))
              _ (slack := 3*j) (by simp only [rank,rankFrames]; omega)
            intro g i hg hi l hl
            rw [value_start] at hg
            apply next (v := none) _ hi l hl
            rw [call_eq]
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(g,i),hg,rfl⟩

end PathPrinting.Balls.Table
