module

public import PathPrinting.Acceptance

@[expose] public section

namespace PathPrinting.Switch

open scoped Pointwise BigOperators

abbrev Joint := Connector × (Σ _ : Quad, Quad)

def connectorHalves (q : ℕ) (c : Connector) : Quad :=
  ((c.2.1, c.1-c.2.1), (c.2.2, 2*q-c.1-c.2.2))

def encodeConnector (r : Quad) : Connector := (r.1.1+r.1.2, r.1.1, r.2.1)

def shiftTotals (c r t : Quad) : Quad :=
  ((c.1.1+(t.1.1-r.1.1), c.1.2+(t.1.2-r.1.2)),
   (c.2.1+(t.2.1-r.2.1), c.2.2+(t.2.2-r.2.2)))

def lengthSwitch (q : ℕ) (x : Joint) : Joint :=
  (encodeConnector x.2.1, ⟨connectorHalves q x.1,
    shiftTotals (connectorHalves q x.1) x.2.1 x.2.2⟩)

lemma switch_valid (q : ℕ) {x : Joint} (hx : x ∈ validJoint q) :
    lengthSwitch q x ∈ validJoint q := by
  simp only [validJoint, validArmChoices, validConnectors, connectors, totals, J,
    arms, validTotals, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_range, Finset.mem_Icc] at hx ⊢
  simp only [lengthSwitch, encodeConnector, connectorHalves, shiftTotals] at ⊢
  omega

lemma switch_involution (q : ℕ) {x : Joint} (hx : x ∈ validJoint q) :
    lengthSwitch q (lengthSwitch q x) = x := by
  simp only [validJoint, validArmChoices, validConnectors, connectors, totals, J,
    arms, validTotals, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_range, Finset.mem_Icc] at hx
  rcases x with ⟨⟨a,b,c⟩, ⟨⟨⟨d,e⟩,⟨f,g⟩⟩, ⟨⟨h,i⟩,⟨j,k⟩⟩⟩⟩
  simp only [lengthSwitch, encodeConnector, connectorHalves, shiftTotals,
    Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, and_true] at hx ⊢
  omega

/-- The sum of the four coordinates. -/
def quadSum (r : Quad) : ℕ := r.1.1 + r.1.2 + r.2.1 + r.2.2

/-- Total chain and arm lengths in the shifted description. -/
def totalLength (q : ℕ) (x : Joint) : ℕ :=
  x.1.1 + (2*q-x.1.1) + quadSum x.2.2

lemma switch_prefixes (q : ℕ) {x : Joint} (hx : x ∈ validJoint q) :
    connectorHalves q (lengthSwitch q x).1 = x.2.1 ∧
    (lengthSwitch q x).2.1 = connectorHalves q x.1 := by
  simp only [validJoint, validArmChoices, validConnectors, connectors, totals, J,
    arms, validTotals, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_range, Finset.mem_Icc] at hx
  rcases x with ⟨⟨a,b,c⟩, ⟨⟨⟨d,e⟩,⟨f,g⟩⟩, ⟨⟨h,i⟩,⟨j,k⟩⟩⟩⟩
  simp only [lengthSwitch, encodeConnector, connectorHalves, shiftTotals,
    Prod.mk.injEq, true_and, and_true] at hx ⊢
  omega

lemma switch_tail (q : ℕ) {x : Joint} (_hx : x ∈ validJoint q) (i : Fin 4) :
    coord (lengthSwitch q x).2.2 i - coord (lengthSwitch q x).2.1 i =
      coord x.2.2 i - coord x.2.1 i := by
  fin_cases i <;> norm_num [lengthSwitch, encodeConnector, connectorHalves, shiftTotals, coord]

lemma switch_totalLength (q : ℕ) {x : Joint} (hx : x ∈ validJoint q) :
    totalLength q (lengthSwitch q x) = totalLength q x := by
  simp only [validJoint, validArmChoices, validConnectors, connectors, totals, J,
    arms, validTotals, Finset.mem_product, Finset.mem_sigma, Finset.mem_filter,
    Finset.mem_range, Finset.mem_Icc] at hx
  simp only [totalLength, quadSum, lengthSwitch, encodeConnector, connectorHalves,
    shiftTotals]
  omega

/-- Reindex any observable by the involution of accepted length proposals. -/
lemma switch_sum (q : ℕ) (f : Joint → ℝ) :
    (∑ x ∈ validJoint q, f (lengthSwitch q x)) = ∑ x ∈ validJoint q, f x := by
  apply Finset.sum_bij' (fun x _ => lengthSwitch q x) (fun x _ => lengthSwitch q x)
  · intro x hx; exact switch_valid q hx
  · intro x hx; exact switch_valid q hx
  · intro x hx; exact switch_involution q hx
  · intro x hx; exact switch_involution q hx
  · intro x hx; rfl

/-- Symmetry of the ordered pair under the uniform accepted-length law. -/
lemma switch_pair_sum (q : ℕ) (f : Joint → Joint → ℝ) :
    (∑ x ∈ validJoint q, f x (lengthSwitch q x)) =
      ∑ x ∈ validJoint q, f (lengthSwitch q x) x := by
  calc
    _ = ∑ x ∈ validJoint q, f (lengthSwitch q x) (lengthSwitch q (lengthSwitch q x)) :=
      (switch_sum q (fun x => f x (lengthSwitch q x))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [switch_involution q hx]

/-- Normalized symmetry, interpreted as the uniform law on accepted length proposals. -/
lemma switch_pair_average (q : ℕ) (f : Joint → Joint → ℝ) :
    (∑ x ∈ validJoint q, f x (lengthSwitch q x)) / (validJoint q).card =
      (∑ x ∈ validJoint q, f (lengthSwitch q x) x) / (validJoint q).card := by
  rw [switch_pair_sum]

/-- Six oriented list pieces in one gadget, including the two arm tails. -/
structure ListPieces (α : Type*) where
  bl : List α
  br : List α
  l1 : List α
  l2 : List α
  r1 : List α
  r2 : List α

def renderPieces {α : Type*} (p : ListPieces α) : List α × List α × List α :=
  (p.bl ++ p.br.reverse, p.l1 ++ p.l2, p.r1 ++ p.r2)

def swapPieces {α : Type*} (p : ListPieces α) : ListPieces α :=
  ⟨p.l1, p.r1, p.bl, p.l2, p.br, p.r2⟩

/-- Split the chain from the left and each arm outward at the specified cuts. -/
def splitPieces {α : Type*} (b l r : List α) (nb nl nr : ℕ) : ListPieces α :=
  ⟨b.take nb, (b.drop nb).reverse, l.take nl, l.drop nl, r.take nr, r.drop nr⟩

lemma split_renderPieces {α : Type*} (p : ListPieces α) :
    splitPieces (renderPieces p).1 (renderPieces p).2.1 (renderPieces p).2.2
      p.bl.length p.l1.length p.r1.length = p := by
  cases p
  simp [splitPieces, renderPieces]

lemma swapPieces_involution {α : Type*} (p : ListPieces α) : swapPieces (swapPieces p) = p := by
  cases p
  rfl

/-- Cutting the switched lists at the inverse cuts and splicing back recovers all inputs. -/
lemma splice_inverse {α : Type*} (p : ListPieces α) :
    renderPieces (swapPieces (splitPieces
      (renderPieces (swapPieces p)).1 (renderPieces (swapPieces p)).2.1
      (renderPieces (swapPieces p)).2.2 p.l1.length p.bl.length p.br.length)) =
      renderPieces p := by
  change renderPieces (swapPieces (splitPieces
    (renderPieces (swapPieces p)).1 (renderPieces (swapPieces p)).2.1
    (renderPieces (swapPieces p)).2.2 (swapPieces p).bl.length
    (swapPieces p).l1.length (swapPieces p).r1.length)) = renderPieces p
  rw [split_renderPieces, swapPieces_involution]

/-- Splicing preserves all occurrences, including repeated labels. -/
lemma splice_occurrences {α : Type*} (p : ListPieces α) :
    ((renderPieces p).1 ++ (renderPieces p).2.1 ++ (renderPieces p).2.2).Perm
      ((renderPieces (swapPieces p)).1 ++ (renderPieces (swapPieces p)).2.1 ++
        (renderPieces (swapPieces p)).2.2) := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  simp only [renderPieces, swapPieces, List.count_append, List.count_reverse]
  omega

end PathPrinting.Switch
