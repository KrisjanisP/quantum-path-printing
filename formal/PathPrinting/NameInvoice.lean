module

public import PathPrinting.NameRun
public import PathPrinting.NameBound

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical Ten Spool Board Beam Paid Forest

variable {R : Rules} {g n p l r D : ℕ} {δ β α : ℝ} {a : Tuning}
  {G : SimpleGraph (Fin n)} {A : Type} {P : Ports G p} {B : Adapter (Fin n) A p r l}
  {O : A → Word r} {s t : Fin n} {h : Public R g n δ α} {ha : a.Models R}

namespace Beam.Bench

variable {b : Bench P B O (portWidth n)} {x : Scratch R n}

/-- Every receipt obeys the hard bound. The cost on success is priced
at the true distance without supplying the distance to the run. -/
def AtRate (b : Bench P B O (portWidth n)) (h : Public R g n δ α)
    (ha : a.Models R) (s t : Fin n) (x : Scratch R n) (β : ℝ) (D : ℕ) :=
  let law := receipt (portWidth n) (b.numbered h ha s t x)
  (∀ z ∈ law.support, (z.2:ℝ) ≤ envelope R l n D n) ∧
  (s ≠ t → ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
    w.length = G.dist s t ∧ Meets law (Printed G s t) (envelope R l n D (G.dist s t)) ((n:ℝ)^(-α)))

theorem Delivered.at_rate (hb : b.Delivered h ha s t x β) (hD : 1 ≤ D) (hc : 2^p ≤ 2*D) :
    b.AtRate h ha s t x β D := by
  have hu := port_width h (le_refl n)
  have hm : ((2^p*n : ℕ):ℝ) ≤ 2*(D:ℝ)*n := by exact_mod_cast Nat.mul_le_mul_right n hc
  have hw : (2:ℝ)^p*(zone G s).card ≤ 2*(D:ℝ)*n := by
    exact_mod_cast Nat.mul_le_mul hc ((Finset.card_le_univ (zone G s)).trans (Fintype.card_fin n).le)
  constructor
  · intro z hz
    have hh := (Nat.cast_le (α := ℝ)).mpr (hb.2.1 z hz)
    rw [wholeLimit_eq] at hh
    exact hh.trans (prices_le R l h.order h.order hD hu hm).2
  · intro hne w hp hd
    have ht := hb.2.2 w hp hd
    have hk : 1 ≤ G.dist s t := Nat.pos_of_ne_zero
      (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne,w.reachable⟩)
    exact ⟨ht.1,ht.2.2.weaken (fun _ hz => hz) (prices_le R l h.order hk hD hu hw).1 le_rfl⟩

variable [Fintype A]

/-- Widths for every issued walk in the very same record, including
traces where the controller ultimately reports timeout or failure. -/
def Work (b : Bench P B O (portWidth n)) (h : Public R g n δ α)
    (ha : a.Models R) (s t : Fin n) (x : Scratch R n) :=
  ∀ z ∈ (b.numbered h ha s t x).support, ∀ w a, (w,.walk a) ∈ z.1.2 →
    Fintype.card (Tape a.J a.a) ≤ 2^(938*(30*size n)) ∧
    Fintype.card (Device A a (portWidth n) p r l) ≤ 2^(3960*size n + 4*(box R n).depth + r*(l+1))

theorem numbered_work (b : Bench P B O (portWidth n)) (h : Public R g n δ α)
    (ha : a.Models R) (s t : Fin n) (x : Scratch R n)
    (hc : 2^p ≤ 2*n) (hp : p ≤ size n) (hA : Fintype.card A ≤ 2^(2*size n)) :
    b.Work h ha s t x := by
  have hm : 2^p*n ≤ 2*n^2 := by rw [sq,← mul_assoc]; exact Nat.mul_le_mul_right _ hc
  unfold Work numbered
  rw [b.whole_eq h ha s t n _ x le_rfl hm,b.rational_eq]
  exact b.record_device h (circuits R n) s t n ((2^p*n:ℕ):ℝ) x (port_width h le_rfl) hp hA

end Beam.Bench

variable [Fintype A]

def Profiled (h : Public R g n δ α) (ha : a.Models R) (β : ℝ) (D : ℕ)
    (P : Ports G p) (s t : Fin n) (f : Fetch (Fin n) (Fin (2^p)))
    (B : Adapter (Fin n) A p r l) (O : A → Word r) :=
  QueryAccess h (circuits R n) P s t f (labelBits n) B O ∧
  ∃ (hb : B.Supplies O P) (hp : 2 ≤ 2^p) (hc : ∀ v, ports G v ≤ 2^p),
    ∀ (m : Dirt) (x : Scratch R n),
      let b : Bench P B O (portWidth n) := ⟨hb,hp,hc,labelBits n,m⟩
      b.Delivered h ha s t x β ∧ b.AtRate h ha s t x β D ∧ b.Work h ha s t x

theorem Ten.Public.profiled (h : Public R g n δ α) (ha : a.Models R) (hd : δ ≤ β)
    (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : Fin n) {f : Fetch (Fin n) (Fin (2^portWidth D))}
    (hf : Numbering G f P.atPort) {B : Adapter (Fin n) A (portWidth D) r l}
    {O : A → Word r} (hb : B.Supplies O P) (hA : Fintype.card A ≤ 2^(2*size n)) :
    Profiled h ha β D P s t f B O := by
  obtain ⟨hq,hb',hp,hc',hv⟩ := h.named ha hd hD hDn hc P s t hf hb
  have hi := (portWidth_spec hD).2.2
  refine ⟨hq,hb',hp,hc',fun m x => ?_⟩
  exact ⟨hv m x,(hv m x).at_rate hD hi,Bench.numbered_work _ h ha s t x
    (hi.trans (Nat.mul_le_mul_left 2 hDn)) (port_width h hDn) hA⟩

end PathPrinting.Electrical
