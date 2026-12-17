module

public import PathPrinting.SharedPower
public import PathPrinting.PortPad

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph GraphFlow Forest Balls Slots Paid Ten Spool

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p g n D : ℕ} {R : Rules} {β α : ℝ} {a : Fetch V (Fin (2^p))}

def Spool.Dyadic (h : Public R g n β α) (P : Ports G p)
    (s t : V) (a : Fetch V (Fin (2^p))) :=
  let c : V → ℕ := fun _ => 2^p
  let M := (2:ℝ)^p*n
  let W := (2:ℝ)^p*(zone G s).card
  Capacity G c ∧ Numbering G a P.atPort ∧ Fits V (Fin (2^p)) R g n n M ∧
  Accounted (journal (Socket.ports P) c h s t a n M) (ceiling n n M) ∧
  ∀ w : G.Walk s t, w.IsPath → DeletionCount w β →
    w.length = G.dist s t ∧ Meets (journal (Socket.ports P) c h s t a n M)
      (fun z => Forest.Printed G s t z.1) (successPrice n (G.dist s t) W) ((n:ℝ)^(-α))

theorem Ten.Public.dyadic_access (h : Public R g n β α) (hn : Fintype.card V = n)
    (P : Ports G p) (hlo : 2 ≤ 2^p) (hhi : 2^p ≤ 2*n)
    (hc : ∀ v, ports G v ≤ 2^p) (ha : Numbering G a P.atPort) (s t : V) :
    Spool.Dyadic h P s t a := by
  let c : V → ℕ := fun _ => 2^p
  let M := (2:ℝ)^p*n
  obtain ⟨hcap, hnum, r, hr, hf, hb, hs⟩ := h.matched hn P hlo hhi hc ha s t
  have hm : M ≤ 2*(n:ℝ)^2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) (by positivity)
  have he : OnePin.mass (cut G s (Balls.weight c)) = (2:ℝ)^p*(zone G s).card := by
    unfold Balls.weight
    rw [terminal_mass]
    simp [c, Finset.sum_const, mul_comm]
  have hw : OnePin.mass (cut G s (Balls.weight c)) ≤ M := by
    rw [he]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_univ (zone G s)).trans hn.le)
      (by positivity)
  obtain ⟨hj, _, hsuccess⟩ := h.shared G c s t (Socket.ports P) a hn n M
  refine ⟨hcap, hnum, hf, hj, ?_⟩
  intro w hp hd
  have hk := (SimpleGraph.dist_le w).trans (hp.length_lt.le.trans hn.le)
  simpa only [he] using hsuccess w hp hd hcap hw hm hk ha

theorem Ten.Public.padded (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : V) {a : Fetch V (Fin (2^portWidth D))}
    (ha : Numbering G a P.atPort) : Spool.Dyadic h P s t a := by
  obtain ⟨hlo, hfit, hhi⟩ := portWidth_spec hD
  exact h.dyadic_access hn P hlo (hhi.trans (Nat.mul_le_mul_left 2 hDn))
    (fun v => (hc v).trans hfit) ha s t

theorem shared_slots (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : V) :
    Spool.Dyadic h P s t (slotFetch P) :=
  h.padded hn hD hDn hc P s t (Numbering.ports P)

theorem shared_list (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (L : Lists G (portWidth D)) (s t : V) :
    Spool.Dyadic h L.ports s t L.neighbor :=
  h.padded hn hD hDn hc L.ports s t (Numbering.list L)

theorem shared_matrix (h : Public R g n β α) (hn : Fintype.card V = n)
    (G : SimpleGraph V) (label : V ↪ Fin (2^portWidth n)) (s t : V) :
    Spool.Dyadic h (matrix G label) s t (slotFetch (matrix G label)) :=
  h.padded hn h.order le_rfl (fun v => (ports_le G v).trans hn.le) (matrix G label) s t
    (Numbering.ports _)

end PathPrinting.Electrical
