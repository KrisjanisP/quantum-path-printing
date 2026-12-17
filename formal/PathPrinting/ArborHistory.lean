module

public import PathPrinting.ArborBids
public import PathPrinting.ArborCoins
public import PathPrinting.ArborDuty
public import PathPrinting.ArborPlug
public import PathPrinting.ArborRuntime

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {A : Type} [DecidableEq A] (s t : Fin n)
  (ha : a+22 ≤ digits n) (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t) (h : Powered s t ha B O m hne)

def entry (i : Index s t ha D) : Book :=
  let e := packet s ha B O m t hne i
  (e.fee,e.extra,coin i,0)

abbrev Journal (n : ℕ) := (Option Bool × List (Fin n)) × Book

/-- A fixed observer for all oracles. The last component increments
at the start of each turn, including the final interrupted turn. -/
def print (K M : ℕ) : Paid (Journal n) :=
  record (numbered s t (Line.positive ha)) (seats n D) a (answer s t ha B O m hne h)
    (entry s t ha B O m hne) (0,0,0,1) (streamFuel (population n)) none
    (deadline (population n) K M)

theorem print_history (K M : ℕ) :
    (print s t ha B O m hne h K M).send (fun z => (z.1,z.2.1)) =
      history s t ha B O m hne h K M := by
  rw [print,deadline_eq]
  exact record_map _ _ _ (answer s t ha B O m hne h) (entry s t ha B O m hne)
    (0,0,0,1) (AddMonoidHom.fst Reader.Counts (Reader.Counts × ℕ × ℕ)) _ _ _

variable {G : SimpleGraph (Fin n)} {P : Ports G (Nat.clog 2 D)}
  (hd : 0 < D) (hD : D ≤ population n) (hp : ∀ v, ports G v ≤ D) (ho : B.Supplies O P)
  (hr : G.Reachable s t)

include hd hD hp ho hr

theorem print_law (K M : ℕ) :
    (print s t ha B O m hne h K M).send Prod.fst =
      streamProgram hr a (seats n D) K M := by
  have he := history_eq s t ha B O m hne hd hD hp ho h hr K M
  rw [← print_history,Paid.send_send] at he
  exact he

theorem print_bounds (K M : ℕ) (y) (hy : y ∈ (print s t ha B O m hne h K M).support) :
    Book.Fits (population n) a l y.2 y.1.1.2.length y.1.2 ∧
      y.2 ≤ deadline (population n) K M := by
  let N := population n
  let b := numbered s t (Line.positive ha)
  let c := seats n D
  let f := answer s t ha B O m hne h
  let e := entry s t ha B O m hne
  let w := deadline N K M
  have project {C : Type} [AddMonoid C] (g : Book →+ C) :
      ((y.1.1,g y.1.2),y.2) ∈ (record b c a f (fun i => g (e i))
        (g (0,0,0,1)) (streamFuel N) none w).support := by
    rw [← record_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  have he := packet_spec s t ha B O m hne hd hD hp ho
  have hm : (y.1.1,y.2) ∈ (streamProgram hr a c K M).support := by
    rw [← print_law s t ha B O m hne h hd hD hp ho hr]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  obtain ⟨φ,hφ,h₀⟩ := stream_credit hr a c
  have ham : (run b a G c).Amortized φ := by
    unfold b numbered
    rw [run_eq _ _ _ hr]
    exact hφ
  have hz : y.1.1.2.length ≤ y.1.2.2.2.2 ∧ y.1.2.2.2.2 ≤ φ none + 2*y.2+1 :=
    tick_count b c a f G (fun i hi => (he i hi).law) ham _ _ _ _
      (project ⟨⟨fun z => z.2.2.2,rfl⟩,fun _ _ => rfl⟩)
  refine ⟨⟨?_,?_,?_,hz.1,?_⟩,?_⟩
  · have hh : ((y.1.1,y.1.2.1),y.2) ∈ (history s t ha B O m hne h K M).support := by
      rw [← print_history]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
    exact history_counts _ _ _ _ _ _ _ hd hD hp ho h _ _ _ hh
  · exact meter_bound b c a f (fun i => (e i).2.1) (basic (digits n))
      (fun i hi => (he i hi).other) _ _ _ _ (project ⟨⟨fun z => z.2.1,rfl⟩,fun _ _ => rfl⟩)
  · exact record_coins b c a f _ _ _ _
      (project ⟨⟨fun z => z.2.2.1,rfl⟩,fun _ _ => rfl⟩)
  · change φ none ≤ 4*attempts (population n) (a+2)+1 at h₀
    omega
  · rw [deadline_eq]
    exact stream_cap hr a c K M _ hm

end PathPrinting.Forest.Arbor
