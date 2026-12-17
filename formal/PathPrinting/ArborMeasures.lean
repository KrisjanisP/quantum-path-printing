module

public import PathPrinting.ArborWalk
public import PathPrinting.ArborDrive
public import PathPrinting.ArborDeck
public import PathPrinting.ArborExact

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l : ℕ} {X A : Type} [DecidableEq A] (s : Fin n)
  (ha : a+22 ≤ digits n) (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n))

namespace Line
variable (L : Line n a X)

/-- Every data argument other than the raw function `O` belongs to the
public address, memory or access model. -/
def measure (h : L.Ready) :=
  let R := L.front (Nat.clog 2 D) (positive ha)
  R.fire (L.decode D (Fin.pos s) ha h) s B O
    (L.engine h) (L.fits ha h) m L.post L.null

variable {G : SimpleGraph (Fin n)} {P : Ports G (Nat.clog 2 D)}
  (hd : 0 < D) (hD : D ≤ population n) (hp : ∀ v, ports G v ≤ D) (ho : B.Supplies O P)
  {w : ℕ} {μ : PMF X}

include hd hD hp ho in
theorem measures (h : L.Ready) (hc : L.Correct G D μ w (positive ha)) :
    let z := L.measure s ha B O m h
    BornOn z.wave z.answer μ ∧ w = 2^L.stages - 1 := by
  obtain ⟨_,F,hg,hk,ht⟩ := hc
  have hf := L.fitted P hd hD hp ha h (Fin.pos s) hg hk
  obtain ⟨_,hn,he⟩ := L.labels D F
  exact ⟨Front.Fitted.at_precision s hf ho ht he L.post (L.reports D F) L.null hn
    (d := L.engine h) (j := L.input h) rfl rfl (L.fits ha h) m, by rw [ht.price,he]⟩

end Line

/-- The observer can only return a constant, sample a fresh fair tape,
or measure the physical registers. Normalization is a proof obligation
on the oracle, never a run-time test on the amplitudes. -/
inductive Event (n a : ℕ) : Type → Type 1 where
  | pure {X : Type} (x : X) : Event n a X
  | toss : Event n a (Symbol (Fin n) (a+2))
  | read {I X : Type} [Fintype I] (z : Result I X) : Event n a X

namespace Event

def fee : {X : Type} → Event n a X → Reader.Counts
  | _, .pure _ | _, .toss => 0
  | _, @read _ _ _I _ _ z => z.counts

def extra : {X : Type} → Event n a X → Reader.Counts
  | _, .pure _ | _, .toss => 0
  | _, @read _ _ _I _ _ z => z.other

def Normal : {X : Type} → Event n a X → Prop
  | _, .pure _ | _, .toss => True
  | _, @read _ _ _I _ _ z => (∑ i, (z.wave i)^2) = 1

def sample : {X : Type} → (e : Event n a X) → e.Normal → PMF X
  | _, .pure x, _ => PMF.pure x
  | _, .toss, _ => fairPair (population n) a
  | _, @read _ _ _I _ _ z, h => BornOn.observe z.wave z.answer h

def Room (A : Type) [Fintype A] (b : ℕ) : {X : Type} → Event n a X → Prop
  | _, .pure _ | _, .toss => True
  | _, @read _ _ I _ _ _ => Fintype.card (Bool × A × I) ≤ 2^b

end Event

namespace Order

def Ready : {X : Type} → Order n a X → Prop
  | _, .save _ | _, .flip => True
  | _, .walk L => L.Ready

theorem Sound.ready {G : SimpleGraph (Fin n)} {hu : 0 < digits n}
    {o : Order n a X} {μ : PMF X} {w : ℕ} (h : o.Sound G D hu μ w) : o.Ready := by
  cases o with
  | save | flip => trivial
  | walk => exact h.1

def engage : {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk L, h => .read (L.measure s ha B O m h)

def unused : {X : Type} → Order n a X → Event n a X
  | _, .save _ => .pure ()
  | _, .flip => .toss
  | _, .walk L => .pure L.null

theorem unused_normal (o : Order n a X) : o.unused.Normal := by cases o <;> trivial

end Order

instance size_dec (V : Type) [Fintype V] (T : ℕ) : Decidable (SizeOK V T) :=
  decidable_of_iff (T ≤ 8*Fintype.card V ∧ T = 2^Nat.log 2 T)
    ⟨fun h => ⟨h.1,_,h.2⟩,fun h => ⟨h.1,log_eq h.2⟩⟩

instance op_dec {V : Type} [Fintype V] {b : Setup V} {c : V → ℕ} (i : Op b c a) :
    Decidable (opOK i) := by cases i <;> rw [opOK] <;> infer_instance

abbrev Index (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) :=
  Address (numbered s t (Line.positive ha)) D a

/-- The empty graph discharges only the numerical preconditions of the
experiment. The guard extends the table beyond all possible requests. -/
def packet (t : Fin n) (hne : s ≠ t) (i : Index s t ha D) : Event n a (Output i) :=
  let o := order (numbered s t (Line.positive ha)) D i
  if h : opOK i then o.engage s ha B O m
      (order_sound s t (Line.positive ha) D ⊥ hne ha i h).ready
    else o.unused

end PathPrinting.Forest.Arbor
