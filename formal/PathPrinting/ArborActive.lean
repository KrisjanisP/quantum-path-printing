module

public import PathPrinting.ArborTicks
public import PathPrinting.ArborMemory
public import PathPrinting.ArborRoll
public import PathPrinting.ArborRequests
public import PathPrinting.ArborPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

abbrev Charges := (Book × ℕ) × ℕ
abbrev Report (n : ℕ) := (Option Bool × List (Fin n)) × Charges

variable {n a D r l K M : ℕ} {A : Type} [DecidableEq A] {s t : Fin n}
  {ha : a+22 ≤ digits n} (C : Console s t ha D)
  (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t) (h : Powered s t ha B O m hne)

def allowance (ha : a+22 ≤ digits n) (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Balance (Fin n) :=
  ⟨deadline (population n) K M,by
    rw [deadline_eq]
    exact powerCutoff_bits (le_trans (by omega : 20 ≤ a+22) ha) hk hm⟩

def chargeEntry (i : Index s t ha D) : Charges :=
  ((entry s t ha B O m hne i,(order (numbered s t (Line.positive ha)) D i).wordTicks),1)

/-- The observer records the stream, physical counts, threshold fuel,
number of individual requests and debit of this one execution. -/
def listen (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) : Paid (Report n) :=
  C.replay (answer s t ha B O m hne h) (chargeEntry (ha := ha) B O m hne) (((0,0,0,1),0),0)
    (streamFuel (population n)) none (allowance ha hk hm)

def Report.journal (z : Report n) : Journal n := (z.1,z.2.1.1)

variable (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)

theorem listen_pulse :
    (listen C B O m hne h hk hm).send (fun z => (z.1,z.2.1)) =
      pulsePrint s t ha B O m hne h K M := by
  rw [listen,C.replay_eq]
  exact record_map _ _ _ _ _ _ (AddMonoidHom.fst (Book × ℕ) ℕ) _ _ _

theorem listen_print :
    (listen C B O m hne h hk hm).send Report.journal = print s t ha B O m hne h K M := by
  rw [← pulsePrint_print,← listen_pulse C B O m hne h hk hm,Paid.send_send]
  rfl

theorem listen_requests (y) (hy : y ∈ (listen C B O m hne h hk hm).support) :
    y.1.2.2 ≤ 2*y.2 + y.1.journal.2.2.2.1 + y.1.journal.2.2.2.2 := by
  let g : Charges →+ ℕ × ℕ × ℕ := ⟨⟨fun z => (z.2,z.1.1.2.2),rfl⟩,fun _ _ => rfl⟩
  let b := numbered s t (Line.positive ha)
  let c := seats n D
  let f := answer s t ha B O m hne h
  let e := chargeEntry (ha := ha) B O m hne
  rw [listen,C.replay_eq] at hy
  have hz : ((y.1.1,g y.1.2),y.2) ∈ (record b c a f (fun i => g (e i))
      (g (((0,0,0,1),0),0)) (streamFuel (population n)) none (deadline (population n) K M)).support := by
    rw [← record_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  exact record_requests b c a f (schedule_credit b c a) _ _ _ _ hz

structure Accounted (a l w : ℕ) (z : Report n) : Prop where
  fits : Book.Fits (population n) a l w z.1.2.length z.journal.2
  pulses : z.2.1.2 ≤ 1100*(digits n)^2*w
  requests : z.2.2 ≤ 2*w + z.journal.2.2.2.1 + z.journal.2.2.2.2

theorem Accounted.calls {w : ℕ} {z : Report n} (hs : Accounted a l w z) :
    z.2.2 ≤ 4*w + 5*attempts (population n) (a+2)+2 := by
  have := hs.requests
  have := hs.fits.ticks
  have := hs.fits.seeds
  omega

theorem listen_accounted (y) (hy : y ∈ (listen C B O m hne h hk hm).support)
    (hf : Book.Fits (population n) a l y.2 y.1.1.2.length y.1.journal.2) :
    Accounted a l y.2 y.1 := by
  refine ⟨hf,?_,listen_requests C B O m hne h hk hm y hy⟩
  have hz : ((y.1.1,y.1.2.1),y.2) ∈ (pulsePrint s t ha B O m hne h K M).support := by
    rw [← listen_pulse C B O m hne h hk hm]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  exact pulsePrint_ticks s t ha B O m hne h K M _ hz

end PathPrinting.Forest.Arbor
