module

public import PathPrinting.SeedIssue

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical

theorem ceil_exponent_pos (α : ℝ) (ha : 0 < α) : 0 < ⌈α⌉₊ :=
  Nat.ceil_pos.mpr ha

theorem ceil_exponent_bounds (α : ℝ) {n : ℕ}
    (hn : 2^(⌈α⌉₊ + 22) ≤ n) :
    ⌈α⌉₊ + 22 ≤ Nat.clog 2 n ∧
      1/(n:ℝ)^⌈α⌉₊ ≤ 1/(n:ℝ)^α := by
  have hc : ⌈α⌉₊ + 22 ≤ Nat.clog 2 n := by
    simpa [Nat.clog_pow 2 _ (by decide)] using Nat.clog_mono_right 2 hn
  have hn1 : 1 ≤ n := by
    have hp : 0 < 2^(⌈α⌉₊ + 22) := by positivity
    omega
  have hn1r : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp := Real.rpow_le_rpow_of_exponent_le hn1r (Nat.le_ceil α)
  rw [Real.rpow_natCast] at hp
  exact ⟨hc, one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) hp⟩

theorem meets_ceil_exponent {A : Type} {p : Paid A} {P : A → Prop} {t α : ℝ}
    {n : ℕ} (hn : 2^(⌈α⌉₊ + 22) ≤ n)
    (hp : p.Meets P t (1/(n:ℝ)^⌈α⌉₊)) :
    p.Meets P t (1/(n:ℝ)^α) :=
  hp.weaken (fun _ h => h) le_rfl (ceil_exponent_bounds α hn).2

variable {V A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {D r l : ℕ}
  {α : ℝ} {hr : G.Reachable s t} {price : ℕ → ℝ}
  {P : ClockProgram (Classical.choice hr) ⌈α⌉₊ (fun _ => slotCapacity D)}
  {U : P.Engines} {E : P.Devices (Nat.clog 2 D)} {S : Ports G (Nat.clog 2 D)}
  {label : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  {B : Adapter V A (Nat.clog 2 D) r l} {O : A → Word r}
  {h : P.Fitted S label E} {hd : P.Priced U} {hb : B.Supplies O S}

theorem TracedQueries.mixed_default_ceil (ht : TracedQueries price h hd hb)
    (hn : 2^(⌈α⌉₊ + 22) ≤ Fintype.card V)
    (hc : ∑ _ : V, slotCapacity D ≤ 2*(Fintype.card V)^2)
    (Q : Tariff) (m : Scratch (Nat.clog 2 (Fintype.card V))) :
    let n := Fintype.card V
    let K := n-1
    let M := 2*D*n
    let u := Q.rate (Nat.clog 2 n) l
    let v := pairWidth n ⌈α⌉₊ + 2
    let z := Flat.reprice (h.oracle hd hb) (h.mixed hd hb Q) (limit n ⌈α⌉₊ K M) (scaleLoad P.machine K M,m)
    let t₀ := price (G.dist s t)
    z.map Prod.fst = (scaleRun P.machine K M).map Prod.fst ∧
      z.Bound ((u+5*v)*powerCutoff n K M + v*startup n ⌈α⌉₊) ∧
      z.Meets (Flat.OnTime (Printed G s t) t₀ (startup n ⌈α⌉₊))
        (((u:ℝ)+5*v)*t₀+v*startup n ⌈α⌉₊) (1/(n:ℝ)^α) := by
  have hm := ht.mixed (ceil_exponent_bounds α hn).1 hc Q m
    (K := Fintype.card V - 1) (Nat.sub_le _ _)
  exact ⟨hm.1, hm.2.1, meets_ceil_exponent hn (hm.2.2 (default_distance hr))⟩

end PathPrinting.Forest
