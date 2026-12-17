module

public import PathPrinting.TypedPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical Ten Spool

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {u g n D : ℕ} {R : Rules} {β α : ℝ} (h : Public R g n β α)
  (hn : Fintype.card V = n)

include hn

theorem query_slots (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, Forest.ports G v ≤ D)
    (P : Ports G (portWidth D)) (label : V ↪ Word u) (s t : V) :
    QueryAccess h (circuits R n) P s t (slotFetch P) label
      (Adapter.direct label (portWidth D)) (P.raw label) :=
  h.query_runs _ hn hD hDn hc P s t _ (Numbering.ports P) label _ _
    (Adapter.direct_supplies label P)

/-- The reverse scan is charged even if the original forward entry is
absent. Here `l = 2^portWidth D`, in addition to the lead query. -/
theorem query_list (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, Forest.ports G v ≤ D)
    (L : Lists G (portWidth D)) (label : V ↪ Word u) (s t : V) :
    QueryAccess h (circuits R n) L.ports s t L.neighbor label
      (Adapter.neighbors label (portWidth D)) (L.raw label) :=
  h.query_runs _ hn hD hDn hc L.ports s t _ (Numbering.list L) label _ _
    (Adapter.neighbors_supplies label L)

theorem query_matrix (G : SimpleGraph V) (label : V ↪ Fin (2^portWidth n)) (s t : V) :
    QueryAccess h (circuits R n) (matrix G label) s t (slotFetch (matrix G label))
      (label.trans (digits _)) (Adapter.bit label s) (matrixRaw G) :=
  h.query_runs _ hn h.order le_rfl (fun v => (Forest.ports_le G v).trans hn.le)
    (matrix G label) s t _ (Numbering.ports _) _ _ _ (Adapter.bit_supplies G label s)

end PathPrinting.Electrical
