module

public import PathPrinting.OffsetEnvelope
public import PathPrinting.TypedTrace
public import PathPrinting.TypedBoundary

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Physical Slots Schedule Spool Ten

abbrev Log := List (ℕ × Action)

def replay (l : ℕ) (xs : Log) : DriverMeter := xs.foldr (fun e u => charge l e.1 e.2 + u) 0

/-- Two batches per turn and one terminal batch. At each copy site reserve
one predicate computation and its inverse, even on a disabled sector. -/
def localCost (u : ℕ) : ℕ × Action → ℕ
  | (w,.walk s) => s.localCost + (2*w+1)*Cuts.rate u s.deleted
  | (_,.flip) | (_,.verify) => 0

def extra (z : Bounds) (u : ℕ) := Setting.tariff z.N + 3*Cuts.rate u z.depth

def Sized (z : Bounds) (u p r l : ℕ) (xs : Log) :=
  ∀ w s, (w,.walk s) ∈ xs →
    s.bill.turns = w ∧ s.Within z ∧ precisionStages s.J s.a ≤ 260*z.N ∧ s.Fits z.N u p r l

theorem log_size {z : Bounds} (hn : 1 ≤ z.N) (u p r l : ℕ) {xs : Log}
    (h : ∀ v ∈ xs, Priced z v.1 v.2) : Sized z u p r l xs := by
  intro w s hs
  obtain ⟨he,hb⟩ : steps s.J s.a = w ∧ s.Within z := h _ hs
  exact ⟨s.bill_turns.trans he,hb,hb.stages hn,hb.fit hn u p r l⟩

/-- The invoice also absorbs the comparison and filter bills. -/
theorem log_cost {z : Bounds} {u p r l : ℕ} {xs : Log} (h : Sized z u p r l xs) :
    (xs.map (localCost u)).sum ≤ extra z u * (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    refine Nat.add_le_add ?_ (ih (fun w s hs => h w s (List.mem_cons_of_mem _ hs)))
    rcases v with ⟨w,s|_|_⟩
    · obtain ⟨he,hb,_,hf⟩ := h w s List.mem_cons_self
      have hw : 0 < w := by rw [← he,s.bill_turns]; exact steps_pos _ s.valid
      rw [extra,Nat.add_mul,localCost]
      apply Nat.add_le_add (hf.2.2.trans (Nat.le_mul_of_pos_right _ hw))
      exact (Nat.mul_le_mul (show 2*w+1 ≤ 3*w by omega)
        (Cuts.rate_mono hb.2.2.2)).trans (le_of_eq (by dsimp; ring))
    · exact Nat.zero_le _
    · exact Nat.zero_le _

abbrev Entry (V : Type) := ((RawOutput V × ℕ) × DriverMeter) × Log

def Audited {X : Type} (z : Bounds) (u p r l : ℕ) (e : (X × DriverMeter) × Log) (w : ℕ) :=
  e.1.2 = replay l e.2 ∧ (e.2.map Prod.fst).sum ≤ w ∧ Sized z u p r l e.2 ∧
    (e.2.map (localCost u)).sum ≤ extra z u * w

namespace Bench
variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p l r u : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  {R : Rules} {g n K : ℕ} {β α M : ℝ} (q : Circuits R n) (h : Public R g n β α)
  (s t : V)

def record (K : ℕ) (M : ℝ) (x : Scratch R n) : Paid (Entry V) :=
  (b.kit (box R n)).record (settingOf P)
    (connected q (Socket.ports P) (fun _ => 2^p) h s t K M x)

theorem record_run (K : ℕ) (M : ℝ) (x : Scratch R n) :
    (b.record q h s t K M x).send Prod.fst = b.run q h s t K M x :=
  (b.kit (box R n)).record_eval _ _

omit [DecidableEq V] in
theorem queue_bound {X : Type} {v : Bounds} (hn : 1 ≤ v.N) (t : QueueCode (Menu P v) X) :
    ∀ z ∈ ((b.kit v).record (settingOf P) t).support, Audited v u p r l z.1 z.2 := by
  intro z hz
  let k := b.kit v
  have hs := k.record_bound (settingOf P) _ z hz
  have hp := k.record_all (settingOf P) _ (Priced v) (setting_price P) z hz
  have hf := log_size hn u p r l hp
  exact ⟨k.record_meter (settingOf P) _ (charge l) (fun op => b.charge_eq op) z hz,
    hs,hf,(log_cost hf).trans (Nat.mul_le_mul_left _ hs)⟩

/-- No assumption about the operands or caps is needed on the trace. -/
theorem record_bound (K : ℕ) (M : ℝ) (x : Scratch R n) :
    ∀ z ∈ (b.record q h s t K M x).support, Audited (box R n) u p r l z.1 z.2 :=
  b.queue_bound (v := box R n) (Nat.one_le_pow _ _ (by decide)) _

end Bench
end PathPrinting.Electrical.Beam
