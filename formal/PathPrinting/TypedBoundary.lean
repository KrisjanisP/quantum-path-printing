module

public import PathPrinting.OffsetQuery
public import PathPrinting.TypedJoint

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam.Bench
open Physical Spool Ten Forest Slots

variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p l r u : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  {R : Rules} {g n K : ℕ} {β α M : ℝ} (q : Circuits R n) (h : Public R g n β α)
  (s t : V) {a : Fetch V (Fin (2^p))}

/-- Accounting and the reference law hold even for an underestimated
budget. Only the success implication uses the two lower bounds. -/
def Budget (a : Fetch V (Fin (2^p))) (K : ℕ) (M : ℝ) (x : Scratch R n) :=
  let W := (2:ℝ)^p*(zone G s).card
  let v := b.run q h s t K M x
  v.send (fun z => z.1.1) =
    (journal (Socket.ports P) (fun _ => 2^p) h s t a K M).send Prod.fst ∧
  Account l R n (ceiling n K M) v ∧
  Paid.Bound (spent v) (hardPrice l R n (ceiling n K M)) ∧
  (G.dist s t ≤ K → W ≤ M → Tracked G s t R n l K M W β α v)

theorem budget (hn : Fintype.card V = n) (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2)
    (x : Scratch R n) (ha : Numbering G a P.atPort) :
    b.Budget q h s t a K M x := by
  have hr := b.account q h s t hk hm x
  refine ⟨b.law q h s t hk hm x ha,hr,hr.hard,?_⟩
  intro hK hw
  apply b.delivers q h s t hk hm x ha
  let c : V → ℕ := fun _ => 2^p
  have hc : Balls.Capacity G c := ⟨fun _ => b.room,b.fits⟩
  have he : OnePin.mass (cut G s (Balls.weight c)) = (2:ℝ)^p*(zone G s).card := by
    unfold Balls.weight
    rw [terminal_mass]
    simp [c,Finset.sum_const,mul_comm]
  intro w hp hd
  have hW : OnePin.mass (cut G s (Balls.weight c)) ≤ M := he.le.trans hw
  simpa only [he] using
    (h.shared G c s t (Socket.ports P) a hn K M).2.2 w hp hd hc hW hm hK ha

end PathPrinting.Electrical.Beam.Bench
