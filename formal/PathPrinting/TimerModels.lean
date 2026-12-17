module

public import PathPrinting.TimerPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph GraphFlow Forest Balls Slots Paid Ten Spool

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {p g n D : ℕ} {R : Rules} {β α : ℝ} {a : Fetch V (Fin (2^p))}

def Spool.SerialAccess (h : Public R g n β α) (q : Circuits R n) (P : Ports G p)
    (s t : V) (a : Fetch V (Fin (2^p))) :=
  let c : V → ℕ := fun _ => 2^p
  let M := (2:ℝ)^p*n
  let W := (2:ℝ)^p*(zone G s).card
  Capacity G c ∧ Numbering G a P.atPort ∧
  Fintype.card (SerialBanks V (Fin (2^p)) R g n) ≤ 2^serialBits R n ∧
  ∀ x : Scratch R n, let run := serial q (Socket.ports P) c h s t a n M x
    Bound run (serialCap R n (ceiling n n M)) ∧
    ∀ w : G.Walk s t, w.IsPath → DeletionCount w β →
      w.length = G.dist s t ∧ Meets run (Printed G s t)
        (serialPrice R n (successPrice n (G.dist s t) W)) ((n:ℝ)^(-α))

theorem Spool.Dyadic.serial_access (h : Public R g n β α) (q : Circuits R n)
    (hn : Fintype.card V = n) (hi : 2^p ≤ 2*n)
    {P : Ports G p} {s t : V} (hd : Dyadic h P s t a) :
    SerialAccess h q P s t a := by
  have hl : Fintype.card (Fin (2^p)) ≤ 2^size n := by
    rw [Fintype.card_fin]
    exact hi.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (logs h.order).2.1))
  have hm : (2:ℝ)^p*n ≤ 2*(n:ℝ)^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  obtain ⟨hc,ha,_,_,hp⟩ := hd
  refine ⟨hc,ha,h.serial_space hn hl,?_⟩
  intro x
  refine ⟨serial_hard _ _ _ _ _ _ _ le_rfl hm x,?_⟩
  intro w hw he
  obtain ⟨hl,hs⟩ := hp w hw he
  exact ⟨hl,serial_success _ _ _ _ _ _ _ le_rfl hm x hs⟩

theorem serial_slots (h : Public R g n β α) (q : Circuits R n) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : V) :
    SerialAccess h q P s t (slotFetch P) :=
  Dyadic.serial_access h q hn ((portWidth_spec hD).2.2.trans (Nat.mul_le_mul_left 2 hDn))
    (shared_slots h hn hD hDn hc P s t)

theorem serial_list (h : Public R g n β α) (q : Circuits R n) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (L : Lists G (portWidth D)) (s t : V) :
    SerialAccess h q L.ports s t L.neighbor :=
  Dyadic.serial_access h q hn ((portWidth_spec hD).2.2.trans (Nat.mul_le_mul_left 2 hDn))
    (shared_list h hn hD hDn hc L s t)

theorem serial_matrix (h : Public R g n β α) (q : Circuits R n) (hn : Fintype.card V = n)
    (G : SimpleGraph V) (label : V ↪ Fin (2^portWidth n)) (s t : V) :
    SerialAccess h q (matrix G label) s t (slotFetch (matrix G label)) :=
  Dyadic.serial_access h q hn (portWidth_spec h.order).2.2 (shared_matrix h hn G label s t)

end PathPrinting.Electrical
