module

public import PathPrinting.ArborMeasures
public import PathPrinting.ArborTurns
public import PathPrinting.ArborLedger

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {X A : Type} [DecidableEq A] (s t : Fin n)
  (ha : a+22 ≤ digits n) (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t)
  {G : SimpleGraph (Fin n)} {P : Ports G (Nat.clog 2 D)}
  (hd : 0 < D) (hD : D ≤ population n) (hp : ∀ v, ports G v ≤ D) (ho : B.Supplies O P)

structure Event.Implements (e : Event n a X) (μ : PMF X) (w l : ℕ) : Prop where
  normal : e.Normal
  law : e.sample normal = μ
  charge : e.fee ≤ w • rates l
  other : e.extra ≤ w • basic (digits n)

include hd hD hp ho in
theorem Order.Sound.implements {o : Order n a X} {μ : PMF X} {w : ℕ}
    (h : o.Sound G D (Line.positive ha) μ w) (hr : o.Ready) :
    (o.engage s ha B O m hr).Implements μ w l := by
  cases o with
  | save | flip =>
    exact ⟨trivial,h.1.symm,⟨Nat.zero_le _,Nat.zero_le _⟩,⟨Nat.zero_le _,Nat.zero_le _⟩⟩
  | walk L =>
    obtain ⟨hb,hw⟩ := L.measures s ha B O m hd hD hp ho hr h
    refine ⟨hb.1,hb.observe_eq,?_,?_⟩
    · change (L.measure s ha B O m hr).counts ≤ w • rates l
      simp only [Line.measure,Front.fire_eq,hw]
      exact counts_le _ (L.budget ha hr).1
    · change (L.measure s ha B O m hr).other ≤ w • basic (digits n)
      simp only [Line.measure,Front.fire_eq,hw]
      obtain ⟨_,F,hg,hk,_⟩ := (show L.Correct G D μ w _ from h)
      obtain ⟨e,U,_,hi⟩ := L.fitted P hd hD hp ha hr (Fin.pos s) hg hk
      have hz := L.budget ha hr
      exact Front.extra_le _ (by omega) (L.span_le hD ha hr _) hi.rotations hz.2.2.1 hz.1

include hD in
theorem Order.room [Fintype A] (hA : Fintype.card A ≤ 2^(2*digits n)) (o : Order n a X)
    (h : o.Ready) : (o.engage s ha B O m h).Room A (187*digits n + r*(l+1)) := by
  cases o with
  | save | flip => trivial
  | walk L => exact L.room hD ha h _ hA

include hd hD hp ho

theorem packet_spec (i : Index s t ha D) (hi : opOK i) :
    (packet s ha B O m t hne i).Implements (observe G i) (debit i) l := by
  rw [packet,dite_eq_left hi]
  exact Order.Sound.implements s ha B O m hd hD hp ho
    (order_sound s t _ D G hne ha i hi) _

/-- Proof-only admissibility of the supplied oracle. -/
def Powered : Prop := ∀ i, (packet s ha B O m t hne i).Normal

theorem powered : Powered s t ha B O m hne := by
  intro i
  by_cases hi : opOK i
  · exact (packet_spec s t ha B O m hne hd hD hp ho i hi).normal
  · rw [packet,dite_eq_right hi]
    exact Order.unused_normal _

omit hd hD hp ho

variable (h : Powered s t ha B O m hne)

def answer (i : Index s t ha D) := (packet s ha B O m t hne i).sample (h i)

def invoice (i : Index s t ha D) := (packet s ha B O m t hne i).fee

/-- The observer is separate from the controller. An answer is the sole
input to the next continuation. The two counters are raw XORs and
local script permutations, in that order. -/
def history (K M : ℕ) :=
  meter (numbered s t (Line.positive ha)) (seats n D) a (answer s t ha B O m hne h)
    (invoice s t ha B O m hne) (streamFuel (population n)) none
    (powerCutoff (population n) K M)

include hd hD hp ho

theorem history_eq (hr : G.Reachable s t) (K M : ℕ) :
    (history s t ha B O m hne h K M).send Prod.fst = streamProgram hr a (seats n D) K M := by
  rw [history,meter,record_eq]
  exact (start_of_ok _ _ _ _ G (fun i hi => congrArg (fun μ => ticket μ (debit i))
    (packet_spec s t ha B O m hne hd hD hp ho i hi).law) _ _).trans
      (law_eq (Line.positive ha) (decodeRank n) (decodeRank_eq n) hr a _ _ _)

theorem history_counts (K M : ℕ) (y) (hy : y ∈ (history s t ha B O m hne h K M).support) :
    y.1.2 ≤ y.2 • rates l :=
  meter_bound _ _ _ _ _ (rates l)
    (fun i hi => (packet_spec s t ha B O m hne hd hD hp ho i hi).charge) _ _ _ _ hy

end PathPrinting.Forest.Arbor
