module

public import PathPrinting.PortDyadic
public import PathPrinting.ModelRates

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph Forest Ten

/-- Even degree one gets two slots so that both pins can be placed.
The address space and the capacity now use exactly the same padding. -/
def portWidth (D : ℕ) := Nat.clog 2 (max 2 D)

theorem portWidth_spec {D : ℕ} (h : 0 < D) :
    2 ≤ 2^portWidth D ∧ D ≤ 2^portWidth D ∧ 2^portWidth D ≤ 2*D := by
  have hl := Nat.le_pow_clog (by decide : 1 < 2) (max 2 D)
  refine ⟨le_trans (le_max_left ..) hl,le_trans (le_max_right ..) hl,?_⟩
  by_cases hd : 2 ≤ D
  · rw [portWidth,max_eq_right hd]
    exact (slotCapacity_bounds h).2
  · obtain rfl : D = 1 := by omega
    decide

variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p l r u g n D : ℕ} {R : Rules} {β α : ℝ}

/-- The same port order serves the data-stack law, private verifier,
and measured terminal script. The price in `Matched` is a shot price. -/
structure Spool.Linked (R : Rules) (g n : ℕ) (β α : ℝ) (P : Ports G p)
    (s t : V) (a : Fetch V (Fin (2^p))) (B : Adapter V A p r l) (O : A → Word r) : Prop where
  matched : Matched R g n β α P s t a
  equipped : Socket.Equipped P
  supplied : B.Supplies O P

theorem Ten.Public.link (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : V) {a : Fetch V (Fin (2^portWidth D))}
    (ha : Numbering G a P.atPort) {B : Adapter V A (portWidth D) r l}
    {O : A → Word r} (hb : B.Supplies O P) :
    Spool.Linked R g n β α P s t a B O := by
  obtain ⟨hlo,hfit,hhi⟩ := portWidth_spec hD
  obtain ⟨hm,he⟩ := dyadic_ports h hn P hlo (hhi.trans (Nat.mul_le_mul_left 2 hDn))
    (fun v => (hc v).trans hfit) ha s t
  exact ⟨hm,he,hb⟩

theorem linked_slots (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (label : V ↪ Word u) (s t : V) :
    Spool.Linked R g n β α P s t (slotFetch P)
      (Adapter.direct label (portWidth D)) (P.raw label) :=
  h.link hn hD hDn hc P s t (Numbering.ports P) (Adapter.direct_supplies label P)

theorem linked_list (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (L : Lists G (portWidth D)) (label : V ↪ Word u) (s t : V) :
    Spool.Linked R g n β α L.ports s t L.neighbor
      (Adapter.neighbors label (portWidth D)) (L.raw label) :=
  h.link hn hD hDn hc L.ports s t (Numbering.list L) (Adapter.neighbors_supplies label L)

theorem linked_matrix (h : Public R g n β α) (hn : Fintype.card V = n)
    (G : SimpleGraph V) (label : V ↪ Fin (2^portWidth n)) (s t : V) :
    Spool.Linked R g n β α (matrix G label) s t (slotFetch (matrix G label))
      (Adapter.bit label s) (matrixRaw G) :=
  h.link hn h.order le_rfl (fun v => (ports_le G v).trans hn.le) (matrix G label) s t
    (Numbering.ports _) (Adapter.bit_supplies G label s)

end PathPrinting.Electrical
