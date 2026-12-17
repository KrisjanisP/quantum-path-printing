module

public import PathPrinting.PulseSpace
public import PathPrinting.PlanTrace

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Plan
variable {P : Pricing} {A : Type} {d m : ℕ} (M : Plan P A d)

/-- Every visit except the final halt has positive price. The fuel
is a bound for defining the law, not an instruction to pad the run. -/
def Fast (p : Paid A) (m : ℕ) :=
  ∀ k, m < k → M.Safe k M.init m ∧ M.Active k M.init ∧
    M.execute k M.init = p.send some

variable {M} {p : Paid A}

theorem Fast.trips (h : M.Fast p m) (x : A) (w : ℕ) :
    ((x,w) ∈ p.support ↔ ∃ n, M.Trip M.init x w n) ∧
    ∀ n, M.Trip M.init x w n → n ≤ w+1 ∧ w ≤ m := by
  obtain ⟨hs,ha,he⟩ := h (m+1) (by omega)
  refine ⟨?_,fun _ ht => Trip.bound M ht hs ha⟩
  rw [← M.support_iff_trip hs,he,Paid.send,PMF.mem_support_map_iff]
  constructor
  · intro hx
    exact ⟨(x,w),hx,rfl⟩
  · rintro ⟨⟨y,v⟩,hy,hv⟩
    simp only [Prod.mk.injEq,Option.some.injEq] at hv
    obtain ⟨rfl,rfl⟩ := hv
    exact hy
end Plan

namespace Forest
variable {V A : Type} [Fintype V] {d m : ℕ} {t : Recipe (Pulse V) A}

private theorem simulate_pulses {S : Pricing} {t : Recipe S A}
    (hpos : ∀ X p w, S X p w → 0 < w)
    (M : Plan S A d) (enc : Recipe S A → Register d)
    {W : Finset (Recipe S A)} (hc : t.Covered W)
    (hs : ∀ r ∈ W, M.step (enc r) = r.emitOp enc)
    (hm : t.Within m) (hz : t.NoZeroReserve) (k : ℕ) (hk : m < k) :
    M.Safe k (enc t) m ∧ M.Active k (enc t) ∧ M.execute k (enc t) = t.law.send some := by
  induction k generalizing t m with
  | zero => omega
  | succ k ih =>
    rw [Plan.Safe,Plan.Active,Plan.execute,hs _ hc.root]
    cases t with
    | stop a => exact ⟨trivial,trivial,(Paid.send_ret _ _).symm⟩
    | reserve w t =>
      have hw : w ≤ m := hm.1
      have hp : 0 < w := hz.1
      obtain ⟨a,b,c⟩ := ih hc.2 hm.2 hz.2 (by omega)
      refine ⟨⟨hw,a⟩,⟨hp,b⟩,?_⟩
      simp only [Recipe.emitOp,Recipe.law,Paid.send_seq,c]
    | ask p w ok next =>
      have hw : w ≤ m := hm.1
      have hp := hpos _ _ _ ok
      have h := fun x hx => ih (hc.2 x hx) (hm.2 x) (hz x) (by omega)
      refine ⟨⟨hw,fun x hx => (h x hx).1⟩,⟨hp,fun x hx => (h x hx).2.1⟩,?_⟩
      simp only [Recipe.emitOp,Recipe.law,Paid.send_seq]
      apply Paid.seq_congr
      intro x i hx
      obtain ⟨y,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have : y = x := (Prod.mk.inj he).1
      subst x
      exact (h y hy).2.2

theorem positive_plan {S : Pricing} {A : Type} {d m : ℕ} {t : Recipe S A}
    (hpos : ∀ X p w, S X p w → 0 < w)
    (ht : t.Stores (2^d)) (hw : t.Within m) (hz : t.NoZeroReserve) :
    ∃ M : Plan S A d, M.Fast t.law m := by
  obtain ⟨W,hc,⟨key⟩⟩ := ht.bits
  obtain ⟨M,enc,hi,hs⟩ := Recipe.compile_pool W key t
  refine ⟨M,fun k hk => ?_⟩
  rw [hi]
  exact simulate_pulses hpos M enc hc hs hw hz k hk

theorem pulse_plan (ht : t.Stores (2^d)) (hw : t.Within m) (hz : t.NoZeroReserve) :
    ∃ M : Plan (Pulse V) A d, M.Fast t.law m :=
  positive_plan (fun _ _ _ ok => ok.positive) ht hw hz

end Forest
end PathPrinting
