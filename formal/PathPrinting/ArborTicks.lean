module

public import PathPrinting.ArborPulseBook
public import PathPrinting.ArborHistory

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {A : Type} [DecidableEq A] (s t : Fin n)
  (ha : a+22 ≤ digits n) (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t) (h : Powered s t ha B O m hne)

/-- Record threshold generation word steps alongside the ordinary print journal. -/
def pulsePrint (K M : ℕ) : Paid ((Option Bool × List (Fin n)) × (Book × ℕ)) :=
  record (numbered s t (Line.positive ha)) (seats n D) a (answer s t ha B O m hne h)
    (fun i => (entry s t ha B O m hne i,
      (order (numbered s t (Line.positive ha)) D i).wordTicks))
    ((0,0,0,1),0) (streamFuel (population n)) none (deadline (population n) K M)

theorem pulsePrint_print (K M : ℕ) :
    (pulsePrint s t ha B O m hne h K M).send (fun z => (z.1,z.2.1)) =
      print s t ha B O m hne h K M := by
  rw [pulsePrint,print]
  exact record_map _ _ _ _ _ _ (AddMonoidHom.fst Book ℕ) _ _ _

theorem pulsePrint_ticks (K M : ℕ) (y) (hy : y ∈ (pulsePrint s t ha B O m hne h K M).support) :
    y.1.2.2 ≤ 1100*(digits n)^2*y.2 := by
  let b := numbered s t (Line.positive ha)
  let c := seats n D
  let f := answer s t ha B O m hne h
  let w := deadline (population n) K M
  let g : (Book × ℕ) →+ Reader.Counts := ⟨⟨fun z => (z.2,0),rfl⟩,fun _ _ => rfl⟩
  let fee : Index s t ha D → Reader.Counts := fun i => ((order b D i).wordTicks,0)
  have hp : ((y.1.1,(y.1.2.2,0)),y.2) ∈
      (meter b c a f fee (streamFuel (population n)) none w).support := by
    change ((y.1.1,g y.1.2),y.2) ∈ (record b c a f
      (fun i => g (entry s t ha B O m hne i,(order b D i).wordTicks))
      (g ((0,0,0,1),0)) (streamFuel (population n)) none w).support
    rw [← record_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  have hc : ∀ i, opOK i → fee i ≤ debit i • ((1100*(digits n)^2,0) : Reader.Counts) := by
    intro i hi
    refine ⟨?_,Nat.zero_le _⟩
    change (order b D i).wordTicks ≤ debit i • (1100*(digits n)^2)
    rw [Nat.nsmul_eq_mul,Nat.mul_comm (debit i)]
    exact order_wordTicks (ha := ha) hne i hi
  have ht := (meter_bound b c a f fee (1100*(digits n)^2,0) hc _ _ _ _ hp).1
  change y.1.2.2 ≤ y.2 • (1100*(digits n)^2) at ht
  rwa [Nat.nsmul_eq_mul,Nat.mul_comm y.2] at ht

variable {G : SimpleGraph (Fin n)} {P : Ports G (Nat.clog 2 D)}
  (hd : 0 < D) (hD : D ≤ population n) (hp : ∀ v, ports G v ≤ D) (ho : B.Supplies O P)
  (hr : G.Reachable s t)

include hd hD hp ho hr

theorem pulsePrint_bounds (K M : ℕ) (y) (hy : y ∈ (pulsePrint s t ha B O m hne h K M).support) :
    Book.Fits (population n) a l y.2 y.1.1.2.length y.1.2.1 ∧
      y.2 ≤ deadline (population n) K M ∧ y.1.2.2 ≤ 1100*(digits n)^2*y.2 := by
  have hz : ((y.1.1,y.1.2.1),y.2) ∈ (print s t ha B O m hne h K M).support := by
    rw [← pulsePrint_print]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  obtain ⟨hb,hw⟩ := print_bounds s t ha B O m hne h hd hD hp ho hr K M _ hz
  exact ⟨hb,hw,pulsePrint_ticks s t ha B O m hne h K M y hy⟩

end PathPrinting.Forest.Arbor
