module

public import PathPrinting.OffsetBudget
public import PathPrinting.OffsetSpace
public import PathPrinting.TimerModels
public import PathPrinting.SortPrice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical Beam Ten Spool Forest
open scoped GraphFlow

variable {V A : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p l r u : ℕ}
  {P : Ports G p} {B : Adapter V A p r l} {O : A → Word r}
  {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α) (q : Circuits R n)

/-- With one padded capacity, use the same device at every height.
The default needs no distance or component bound from the caller. -/
def Spool.QueryAccess (P : Ports G p) (s t : V)
    (a : Fetch V (Fin (2^p))) (label : V ↪ Word u)
    (B : Adapter V A p r l) (O : A → Word r) :=
  let M := (2:ℝ)^p*n
  let W := (2:ℝ)^p*(zone G s).card
  Numbering G a P.atPort ∧
  Fintype.card (SerialBanks V (Fin (2^p)) R g n) ≤ 2^serialBits R n ∧
  Resumable (Socket.ports P) (fun _ => 2^p) h a ∧
  Sorting R n ∧
  (∀ (D : SimpleGraph V) (j : ℕ), j ≤ (driver R g n).A.b.K →
    Fintype.card (Suspended V (Fin (2^p)) R g n) *
      Fintype.card (Tables D (Fin (2^p)) R g n j) * testStates n *
      Fintype.card (Board.Slide.File (R.batches*size n)) ≤ 2^(sortFactor R * size n ^ 2)) ∧
  ∃ (hb : B.Supplies O P) (hp : 2 ≤ 2^p) (hc : ∀ v, ports G v ≤ 2^p),
    ∀ (m : Dirt) (x : Electrical.Scratch R n),
      let b : Bench P B O u := ⟨hb,hp,hc,label,m⟩
      let e := b.run q h s t n M x
      e.send (fun z => z.1.1) =
        (journal (Socket.ports P) (fun _ => 2^p) h s t a n M).send Prod.fst ∧
      Tracked G s t R n l n M W β α e ∧
      b.Costed q h s t n M x ∧
      ∀ K M', K ≤ n → M' ≤ 2*(n:ℝ)^2 →
        b.Budget q h s t a K M' x ∧ b.Costed q h s t K M' x

theorem Ten.Public.query_access (hn : Fintype.card V = n) (hp : 2 ≤ 2^p)
    (hi : 2^p ≤ 2*n) (hc : ∀ v, ports G v ≤ 2^p)
    (P : Ports G p) (s t : V) {a : Fetch V (Fin (2^p))} (ha : Numbering G a P.atPort)
    (label : V ↪ Word u) (hb : B.Supplies O P) :
    QueryAccess h q P s t a label B O := by
  have hr := h.dyadic_access hn P hp hi hc ha s t
  have hs := hr.serial_access h q hn hi
  have hm : (2:ℝ)^p*n ≤ 2*(n:ℝ)^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  have hw : Fintype.card (Fin (2^p)) ≤ 2^size n := by
    rw [Fintype.card_fin]
    exact hi.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (logs h.order).2.1))
  refine ⟨ha,hs.2.2.1,h.resumable hn hw _ _ _,sorting R n,fun D _ hj => h.sort_space hn hw D hj,
    hb,hp,hc,?_⟩
  intro m x
  let b : Bench P B O u := ⟨hb,hp,hc,label,m⟩
  have pair (K M') (hk : K ≤ n) (hm' : M' ≤ 2*(n:ℝ)^2) :=
    let hB := b.budget q h s t hn hk hm' x ha
    And.intro hB (b.costed q h s t hk hm' x hB)
  exact ⟨b.law q h s t le_rfl hm x ha,b.delivers q h s t le_rfl hm x ha hr.2.2.2.2,
    (pair _ _ le_rfl hm).2,pair⟩

/-- In every recorded walk, including one on a faulty history, the
arithmetic tape and the device registers fit the same public widths. -/
theorem Beam.Bench.record_device [Fintype A] (b : Bench P B O u)
    (s t : V) (K : ℕ) (M : ℝ) (x : Scratch R n)
    (hu : u ≤ size n) (hp : p ≤ size n) (ha : Fintype.card A ≤ 2^(2*size n)) :
    ∀ z ∈ (b.record q h s t K M x).support, ∀ w a, (w,.walk a) ∈ z.1.2 →
      Fintype.card (Beam.Tape a.J a.a) ≤ 2^(938*(30*size n)) ∧
      Fintype.card (Device A a u p r l) ≤ 2^(3960*size n + 4*(box R n).depth + r*(l+1)) := by
  intro z hz w a hw
  obtain ⟨_,hs,_,hf⟩ := (b.record_bound q h s t K M x z hz).2.2.1 w a hw
  exact ⟨hf.1,Setting.device hs (Nat.one_le_pow _ _ (by decide)) hu hp ha⟩

end PathPrinting.Electrical
