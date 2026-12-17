module

public import PathPrinting.PortPower

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Ten Forest Physical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] {G : SimpleGraph V} {s t : V}
  {R : Rules} {g n D : ℕ} {β α : ℝ} {a : Fetch V I} {slots : List I} {S : Socket G I}

def Spool.Connected (R : Rules) (g n D : ℕ) (β α : ℝ) (S : Socket G I) (s t : V)
    (a : Fetch V I) :=
  let M := 2*(D:ℝ)*n
  let W := 2*(D:ℝ)*(zone G s).card
  ∃ r : Spool.Writer R g n G (fun _ => 2*D) I,
    Spool.Transmits S (fun _ => 2*D) s t a r ∧
    Spool.Fits V I R g n n M ∧ Observer.Covered (Spool.history r n M) (ceiling n n M) ∧
    ∀ p : G.Walk s t, p.IsPath → DeletionCount p β →
      p.length = G.dist s t ∧ Spool.Delivers r n M s t W α

theorem Spool.Access.connect (ha : Spool.Access R g n D β α G s t slots a)
    (h : Public R g n β α) (hn : Numbering G a S.slot) (hl : ∀ i, i ∈ slots) :
    Spool.Connected R g n D β α S s t a := by
  obtain ⟨r,hr,hz⟩ := ha
  exact ⟨r,hr.transmits h hn hl,hz⟩

theorem ports_list (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (L : Lists G (Nat.clog 2 D)) (s t : V) :
    Spool.Connected R g n D β α (Socket.list L) s t L.neighbor :=
  (frames_list h hn hD hDn hc L s t).connect h (Numbering.list L) List.mem_finRange

theorem ports_slots (h : Public R g n β α) (hn : Fintype.card V = n)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (Nat.clog 2 D)) (s t : V) :
    Spool.Connected R g n D β α (Socket.ports P) s t (slotFetch P) :=
  (frames_slots h hn hD hDn hc P s t).connect h (Numbering.ports P) List.mem_finRange

theorem ports_matrix (h : Public R g n β α) (hn : Fintype.card V = n)
    (test : V → V → Bool) (ht : ∀ u v, G.Adj u v ↔ test u v = true) (s t : V) :
    Spool.Connected R g n n β α (Socket.matrix test ht) s t (matrixFetch test) :=
  (frames_matrix h hn test ht s t).connect h (Numbering.matrix test ht) (by simp)

end PathPrinting.Electrical
