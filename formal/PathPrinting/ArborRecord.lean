module

public import PathPrinting.ArborObserve
public import PathPrinting.ArborBuffer
public import PathPrinting.ArborAdditive

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

abbrev Columns := Charges × ℕ
abbrev Receipt (n : ℕ) := (Option Bool × List (Fin n)) × Columns

variable {n a D r l K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {A : Type} [DecidableEq A] (C : Console s t ha D)
  (e : Engines) (d : Dirty s t ha D) (B : Adapter (Fin n) A (Nat.clog 2 D) r l)
  (O : A → Word r) (m : Scratch (digits n)) (hne : s ≠ t)
  (h : Powered s t ha B O m hne) (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)

def Receipt.report (z : Receipt n) : Report n := (z.1,z.2.1)

def billing (i : Index s t ha D) : Columns :=
  (chargeEntry B O m hne i,chalk e d hne i)

/-- `receipt` observes the six-word arithmetic as well as the seven-word
driver, without passing the resulting counters back to the controller. -/
def receipt : Paid (Receipt n) :=
  C.replay (answer s t ha B O m hne h) (billing e d B O m hne) ((((0,0,0,1),0),0),0)
    (streamFuel (population n)) none (allowance ha hk hm)

theorem receipt_listen :
    (receipt C e d B O m hne h hk hm).send Receipt.report = listen C B O m hne h hk hm := by
  rw [receipt,listen,C.replay_eq,C.replay_eq]
  exact record_map _ _ _ _ _ _ (AddMonoidHom.fst Charges ℕ) _ _ _

theorem receipt_pencil (y) (hy : y ∈ (receipt C e d B O m hne h hk hm).support) :
    y.1.2.2 ≤ pencil (digits n) * y.1.report.2.1.2 := by
  let P : Columns → Prop := fun u => u.2 ≤ pencil (digits n)*u.1.1.2
  have hop (i : Index s t ha D) (hi : opOK i) : P (billing e d B O m hne i) :=
    chalk_le e d hne i hi
  have add (u v : Columns) (hu : P u) (hv : P v) : P (u+v) := by
    change u.2+v.2 ≤ pencil (digits n)*(u.1.1.2+v.1.1.2)
    rw [Nat.mul_add]
    exact Nat.add_le_add hu hv
  rw [receipt,C.replay_eq] at hy
  exact record_closed _ _ _ _ _ _ P (Nat.zero_le _) (Nat.zero_le _) add hop _ _ _ y hy

def Receipt.cost (a : ℕ) (Q : Tariff) (request : ℕ) (z : Receipt n) : ℕ :=
  z.report.cost a Q 0 request + z.2.2

def Receipt.Pays (a l : ℕ) (time : ℝ) (z : Receipt n) : Prop :=
  z.report.Pays a l time ∧
  ∀ Q request, (z.cost a Q request:ℝ) ≤
    (multiplier (digits n) l Q (pencil (digits n)) request:ℝ)*time +
      startup (population n) a request

theorem Receipt.pays {z : Receipt n} {time : ℝ} (hb : z.report.Pays a l time)
    (hw : z.2.2 ≤ pencil (digits n)*z.report.2.1.2) : z.Pays a l time := by
  refine ⟨hb,fun Q request => le_trans ?_ (hb.2 Q (pencil (digits n)) request)⟩
  apply Nat.cast_le.mpr
  simp only [Receipt.cost,Report.cost,Nat.zero_mul,Nat.add_zero]
  omega

end PathPrinting.Forest.Arbor
