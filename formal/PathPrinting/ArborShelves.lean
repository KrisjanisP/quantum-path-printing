module

public import PathPrinting.ArborMemory
public import PathPrinting.ArborCountPlug

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Dialogue

namespace Station
variable {V : Type} [Fintype V] {b : Setup V} {c : V → ℕ} {a : ℕ} (C : Station b c a)

/-- Every reply path terminates within a common fuel bound independent
of the fallback. The residual dialogue here is a proof witness. -/
def Live (z : C.State) : Prop :=
  ∃ (k : ℕ) (t : Micro b c (a+2) (Turn V a)), t.Uses opOK ∧
    ∀ fallback, Instruction.unroll C.step fallback k z = t

theorem enter_live (x : StreamState V a) (m : Balance V) : C.Live (C.enter x m) :=
  ⟨codes V a, countSchedule b c a x m.val, by
    rw [countSchedule_eq]
    exact schedule_ok b c a x m.val, fun f => C.counted f x m⟩

/-- Legality persists even after a reply of probability zero. -/
theorem advances {z : C.State} {i : Op b c (a+2)} {next : Output i → C.State}
    (hz : C.Live z) (hs : C.step z = .ask i next) :
    opOK i ∧ ∀ x, C.Live (next x) := by
  obtain ⟨k,t,ht,h⟩ := hz
  cases k with
  | zero =>
    have he := (h (.stop none)).trans (h (.stop (some (.inl true)))).symm
    simp only [Instruction.unroll,Dialogue.stop.injEq,reduceCtorEq] at he
  | succ k =>
    simp only [Instruction.unroll,hs] at h
    rw [← h (.stop none)] at ht
    refine ⟨ht.1,fun x => ⟨k,_,ht.2 x,fun f => ?_⟩⟩
    have he := (h f).trans (h (.stop none)).symm
    simp only [Dialogue.ask.injEq,heq_eq_eq,true_and] at he
    exact congrFun he x

end Station

set_option synthInstance.maxSize 1024
open scoped Classical
variable {n a D r l K M : ℕ} {A : Type} [Fintype A] [DecidableEq A] {s t : Fin n}
  {ha : a+22 ≤ digits n} (C : Console s t ha D)
  (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t)

abbrev Action := Dialogue.Instruction (panel (numbered s t (Line.positive ha)) (seats n D) (a+2))
  (Turn (Fin n) a) C.State

def Shelf (K M : ℕ) : Action C → Type
  | .halt _ => Balance (Fin n) × Named n a K M
  | .ask i _ => Holding (ha := ha) B O m hne K M i

instance shelfFinite (z : Action C) : Fintype (Shelf C B O m hne K M z) := by
  cases z <;> unfold Shelf <;> infer_instance

/-- The pending instruction and hence the sizes of all its registers
are determined by the live state, without a separate address table. -/
abbrev Cabinet (K M : ℕ) :=
  Σ z : {z : C.State // C.Live z}, Shelf C B O m hne K M (C.step z.val)

theorem cabinet_card (hD : D ≤ population n) (hA : Fintype.card A ≤ 2^(2*digits n))
    (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2) :
    Fintype.card (Cabinet C B O m hne K M) ≤
      2^(activeWidth a*digits n + r*(l+1)) := by
  have local_bound (z : {z : C.State // C.Live z}) :
      Fintype.card (Shelf C B O m hne K M (C.step z.val)) ≤
        2^(bufferWidth a*digits n + r*(l+1)) := by
    cases he : C.step z.val with
    | ask i next => exact holding_card (ha := ha) B O m hne hD hA hk hm i (C.advances z.property he).1
    | halt =>
      change Fintype.card (Balance (Fin n) × Named n a K M) ≤ _
      rw [Fintype.card_prod]
      have hb : Fintype.card (Balance (Fin n)) ≤ 2^(400*digits n) := (Fintype.card_fin _).le
      refine (Nat.mul_le_mul hb (named_card s ha hm hk)).trans ?_
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      simp only [bufferWidth,Nat.add_mul]
      omega
  unfold Cabinet
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun z _ => local_bound z)).trans ?_
  rw [Finset.card_univ,Nat.nsmul_eq_mul]
  conv_rhs => rw [activeWidth,Nat.add_mul,Nat.add_assoc,pow_add]
  exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le C.Live).trans C.room)

end PathPrinting.Forest.Arbor
