module

public import PathPrinting.OffsetSample
public import PathPrinting.TypedSource

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam.Bench
open Physical Spool Ten Paid

variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p l r u : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r} (b : Bench P B O u)
  {R : Rules} {g n K : ℕ} {β α M : ℝ} (q : Circuits R n) (h : Public R g n β α)
  (s t : V)

/-- For fixed graph and ports, `kit` supplies the raw implementation.
The terminal reader, verifier and walk turns share the adapter and oracle. -/
def run (K : ℕ) (M : ℝ) (x : Scratch R n) : RawLog V :=
  (b.kit (box R n)).eval (connected q (Socket.ports P) (fun _ => 2^p) h s t K M x)

theorem run_eq (K : ℕ) (M : ℝ) (x : Scratch R n) {a : Fetch V (Fin (2^p))}
    (ha : Numbering G a P.atPort) :
    b.run q h s t K M x = auditRun q h s t a (b.kit (box R n)) K M x := by
  unfold run auditRun
  rw [connected_eq _ _ _ _ _ _ _ _ _ ha]

theorem account (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n) :
    Account l R n (ceiling n K M) (b.run q h s t K M x) := by
  rw [b.run_eq q h s t K M x (Numbering.ports P)]
  exact audit_bound q h s t _ (b.kit _) hk hm x

theorem law (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n)
    {a : Fetch V (Fin (2^p))} (ha : Numbering G a P.atPort) :
    (b.run q h s t K M x).send (fun z => z.1.1) =
      (journal (Socket.ports P) (fun _ => 2^p) h s t a K M).send Prod.fst := by
  rw [b.run_eq q h s t K M x ha]
  exact audit_output q h s t a (b.kit _) hk hm x

theorem delivers (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (x : Scratch R n)
    {a : Fetch V (Fin (2^p))} (ha : Numbering G a P.atPort) {W : ℝ}
    (hs : ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
      w.length = G.dist s t ∧ Meets (journal (Socket.ports P) (fun _ => 2^p) h s t a K M)
        (fun z => Forest.Printed G s t z.1) (successPrice n (G.dist s t) W) ((n:ℝ)^(-α))) :
    Tracked G s t R n l K M W β α (b.run q h s t K M x) := by
  rw [b.run_eq q h s t K M x ha]
  exact tracked q h s t a (b.kit _) hk hm x hs

end PathPrinting.Electrical.Beam.Bench
