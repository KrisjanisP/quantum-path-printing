module

public import PathPrinting.NameInvoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical Ten Board Beam

variable {R : Rules} {g n D : ℕ} {δ β α : ℝ} {a : Tuning}
  {G : SimpleGraph (Fin n)} (h : Public R g n δ α) (ha : a.Models R) (hd : δ ≤ β)

include hd in
theorem named_slots (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, Forest.ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : Fin n) :
    Profiled h ha β D P s t (slotFetch P)
      (Adapter.direct (labelBits n) (portWidth D)) (P.raw (labelBits n)) :=
  h.profiled ha hd hD hDn hc P s t (Numbering.ports P) (Adapter.direct_supplies _ P)
    (request_width ((Fintype.card_fin n).le.trans h.window.size) (port_width h hDn))

include hd in
theorem named_list (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, Forest.ports G v ≤ D)
    (L : Lists G (portWidth D)) (s t : Fin n) :
    Profiled h ha β D L.ports s t L.neighbor
      (Adapter.neighbors (labelBits n) (portWidth D)) (L.raw (labelBits n)) :=
  h.profiled ha hd hD hDn hc L.ports s t (Numbering.list L) (Adapter.neighbors_supplies _ L)
    (request_width ((Fintype.card_fin n).le.trans h.window.size) (port_width h hDn))

include hd in
theorem named_matrix (G : SimpleGraph (Fin n)) (s t : Fin n) :
    Profiled h ha β n (matrix G (column n)) s t (slotFetch (matrix G (column n)))
      (Adapter.bit (column n) s) (matrixRaw G) :=
  h.profiled ha hd h.order le_rfl (fun v => (Forest.ports_le G v).trans (Fintype.card_fin n).le)
    (matrix G (column n)) s t (Numbering.ports _) (Adapter.bit_supplies G (column n) s)
    (matrix_width ((Fintype.card_fin n).le.trans h.window.size))

def NumberedRuns (h : Public R g n δ α) (ha : a.Models R) (β : ℝ) :=
  ∀ (G : SimpleGraph (Fin n)) (s t : Fin n),
    Profiled h ha β n (matrix G (column n)) s t (slotFetch (matrix G (column n)))
      (Adapter.bit (column n) s) (matrixRaw G) ∧
    ∀ D, 0 < D → D ≤ n → (∀ v, Forest.ports G v ≤ D) →
      (∀ P : Ports G (portWidth D), Profiled h ha β D P s t (slotFetch P)
        (Adapter.direct (labelBits n) (portWidth D)) (P.raw (labelBits n))) ∧
      (∀ L : Lists G (portWidth D), Profiled h ha β D L.ports s t L.neighbor
        (Adapter.neighbors (labelBits n) (portWidth D)) (L.raw (labelBits n)))

include hd in
theorem Ten.Public.numbered_runs : NumberedRuns h ha β := by
  intro G s t
  exact ⟨named_matrix h ha hd G s t,fun _ hD hDn hc =>
    ⟨fun P => named_slots h ha hd hD hDn hc P s t,fun L => named_list h ha hd hD hDn hc L s t⟩⟩

end PathPrinting.Electrical
