module

public import PathPrinting.WholeRun
public import PathPrinting.NameChoice

@[expose] public section
namespace PathPrinting.Electrical
open Physical Ten Spool Board Beam Paid Forest

/-- In the matrix model the column and the vertex use the same name. -/
def column (n : ℕ) : Fin n ↪ Fin (2^portWidth n) :=
  Fin.castLEEmb ((le_max_right 2 n).trans (Nat.le_pow_clog (by decide) _))

def labelBits (n : ℕ) : Fin n ↪ Word (portWidth n) := (column n).trans (digits _)

theorem labelBits_val {n : ℕ} (v : Fin n) (i : Fin (portWidth n)) :
    labelBits n v i = v.val.testBit i.val := rfl

noncomputable section
variable {R : Rules} {g n p l r : ℕ} {δ β α : ℝ} {a : Tuning}
  {G : SimpleGraph (Fin n)} {A : Type}

namespace Beam.Bench

variable {P : Ports G p} {B : Adapter (Fin n) A p r l} {O : A → Word r}
  (b : Bench P B O (portWidth n)) (h : Public R g n δ α) (ha : a.Models R)
  (s t : Fin n) (x : Scratch R n)

/-- The default run is given neither a path nor its length. -/
def numbered := b.whole h ha s t n (2^p*n) x

def Delivered (β : ℝ) :=
  let u := portWidth n
  let T := successPrice n (G.dist s t) ((2:ℝ)^p*(zone G s).card)
  let m := wholeLimit n n (2^p*n)
  let v := b.numbered h ha s t x
  Itemized l u p r R n m v ∧
  Bound (receipt u v) (limit l u R n m) ∧
  ∀ w : G.Walk s t, w.IsPath → GraphFlow.DeletionCount w β →
    w.length = G.dist s t ∧
    Meets v (fun z => Printed G s t z.1.1.1 ∧ z.1.2 = replay l z.2 ∧
      Sized (box R n) u p r l z.2 ∧ (total u z : ℝ) ≤ price l u R n T) T ((n:ℝ)^(-α)) ∧
    Meets (receipt u v) (Printed G s t) (price l u R n T) ((n:ℝ)^(-α))

theorem numbered_delivers (hd : δ ≤ β) (hi : 2^p ≤ 2*n) :
    b.Delivered h ha s t x β := by
  have hm : 2^p*n ≤ 2*n^2 := by rw [sq,← mul_assoc]; exact Nat.mul_le_mul_right _ hi
  have hc := b.whole_bound h ha s t n (2^p*n) x hd (Fintype.card_fin n) le_rfl hm
  have hw : (2:ℝ)^p*(zone G s).card ≤ ((2^p*n : ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (2^p) ((Finset.card_le_univ (zone G s)).trans
      (Fintype.card_fin n).le)
  unfold Delivered
  rw [wholeLimit_eq]
  refine ⟨hc.2.1,hc.2.2.1,fun w hp hcount => ?_⟩
  have hk := (SimpleGraph.dist_le w).trans (hp.length_lt.le.trans (Fintype.card_fin n).le)
  exact hc.2.2.2 hk hw w hp hcount

end Beam.Bench

/-- One numbering on all original ports, with the same keys and
integer boot dimensions for every graph on these labels. -/
def NamedAccess (h : Public R g n δ α) (ha : a.Models R) (β : ℝ)
    (P : Ports G p) (s t : Fin n) (fetch : Fetch (Fin n) (Fin (2^p)))
    (B : Adapter (Fin n) A p r l) (O : A → Word r) :=
  QueryAccess h (circuits R n) P s t fetch (labelBits n) B O ∧
  ∃ (hb : B.Supplies O P) (hp : 2 ≤ 2^p) (hc : ∀ v, ports G v ≤ 2^p),
    ∀ (m : Dirt) (x : Scratch R n),
      let b : Bench P B O (portWidth n) := ⟨hb,hp,hc,labelBits n,m⟩
      b.Delivered h ha s t x β

theorem Ten.Public.named (h : Public R g n δ α) (ha : a.Models R) (hd : δ ≤ β)
    {D : ℕ} (hD : 0 < D) (hDn : D ≤ n) (hc : ∀ v, ports G v ≤ D)
    (P : Ports G (portWidth D)) (s t : Fin n) {f : Fetch (Fin n) (Fin (2^portWidth D))}
    (hf : Numbering G f P.atPort) {B : Adapter (Fin n) A (portWidth D) r l}
    {O : A → Word r} (hb : B.Supplies O P) :
    NamedAccess h ha β P s t f B O := by
  obtain ⟨hp,hf',hi⟩ := portWidth_spec hD
  refine ⟨h.query_runs _ (Fintype.card_fin n) hD hDn hc P s t _ hf _ _ _ hb,
    hb,hp,fun v => (hc v).trans hf',?_⟩
  intro m x
  exact Bench.numbered_delivers _ h ha s t x hd (hi.trans (Nat.mul_le_mul_left 2 hDn))

end
end PathPrinting.Electrical
