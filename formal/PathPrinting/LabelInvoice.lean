module

public import PathPrinting.FiniteTrial
public import PathPrinting.Invoice
public import PathPrinting.Paid
public import PathPrinting.MeasuredCode
public import PathPrinting.CodeBill

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph Hash Direction Confidence Schedule MeasureTheory
open scoped Classical
variable {V A I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} (Q : Search G)
  {r L n : ℕ}

/-- Push the finite Bernoulli transcript through a decision tree that
returns its own bill. The bound used in a weakening need not be observed. -/
def labelCall (T : I → LabelTask V r) {g : Q.Reports I r → A}
    {cost : Q.Reports I r → ℕ} (tree : Q.Reads I r n g cost) : Paid A :=
  finiteLaw (Q.labelLaw T) (measurable_takeSlots n) fun u =>
    let e := estimate n (padSlots false u)
    (g e,tree.invoice.choose e)

theorem labelCall_cap (T : I → LabelTask V r) {g : Q.Reports I r → A}
    {cost : Q.Reports I r → ℕ} (tree : Q.Reads I r n g cost)
    {M : ℕ} (h : ∀ e, cost e ≤ M) : Paid.Bound (Q.labelCall T tree) M := by
  intro y hy
  unfold labelCall at hy
  obtain ⟨u,rfl⟩ := finiteLaw_support _ _ _ hy
  exact (tree.invoice.choose_spec.2 _).trans (h _)

theorem labelCall_good [Nonempty I] (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ)
    (T : I → LabelTask V r) (ht : ∀ i, Q.Supported (T i))
    {g : Q.Reports I r → A} {cost : Q.Reports I r → ℕ}
    (tree : Q.Reads I r (Q.labelTrials I r δ) g cost) {P : A → Prop} {t : ℝ}
    (h : ∀ e, Q.LabelsReady T (Q.labelTrials I r δ) e → P (g e) ∧ (cost e:ℝ) ≤ t) :
    Paid.Meets (Q.labelCall T tree) P t δ := by
  unfold Paid.Meets labelCall miss
  rw [finiteLaw_event]
  apply (measureReal_mono ?_).trans (Q.labels hQ T ht δ hδ)
  intro ω hbad hg
  apply hbad
  simp only [estimate_pad]
  obtain ⟨hp,ht'⟩ := h _ hg
  exact ⟨hp,(Nat.cast_le.mpr (tree.invoice.choose_spec.2 _)).trans ht'⟩

def labelCap (I : Type) [Fintype I] (r : ℕ) (δ : ℝ) :=
  (r+1)*(Q.labelTrials I r δ*(156*tick Q.K))

/-- The specific label routines return the price of each visited
label, rather than a choice of invoice for a weakened certificate. -/
def observedLabel (T : I → LabelTask V r) (n : ℕ)
    (g : Q.Reports I r → A) (cost : Q.Reports I r → ℕ) : Paid A :=
  finiteLaw (Q.labelLaw T) (measurable_takeSlots n) fun u =>
    let e := estimate n (padSlots false u)
    (g e,cost e)

theorem observedLabel_cap (T : I → LabelTask V r) (δ : ℝ)
    (g : Q.Reports I r → A) (cost : Q.Reports I r → ℕ) {b : ℕ}
    (hc : ∀ e, cost e ≤ b*Q.most (Q.labelTrials I r δ) e) :
    Paid.Bound (Q.observedLabel T (Q.labelTrials I r δ) g cost) (b*Q.labelCap I r δ) := by
  intro y hy
  unfold observedLabel at hy
  obtain ⟨u,rfl⟩ := finiteLaw_support _ _ _ hy
  exact (hc _).trans (Nat.mul_le_mul_left b (Q.most_cap _ _))

theorem observedLabel_good [Nonempty I] (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ)
    (T : I → LabelTask V r) (ht : ∀ i, Q.Supported (T i))
    (g : Q.Reports I r → A) (cost : Q.Reports I r → ℕ) {b : ℕ}
    (hc : ∀ e, cost e ≤ b*Q.most (Q.labelTrials I r δ) e)
    {P : A → Prop} (h : ∀ e, Q.LabelsReady T (Q.labelTrials I r δ) e → P (g e)) :
    Paid.Meets (Q.observedLabel T (Q.labelTrials I r δ) g cost) P
      ((b:ℝ)*Q.labelBudget r (Q.labelTrials I r δ)) δ := by
  unfold Paid.Meets observedLabel miss
  rw [finiteLaw_event]
  apply (measureReal_mono ?_).trans (Q.labels hQ T ht δ hδ)
  intro ω hbad hg
  apply hbad
  simp only [estimate_pad]
  refine ⟨h _ hg,(Nat.cast_le.mpr (hc _)).trans ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Q.most_le _ _ _ hg) (by positivity)

def readCall (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L) :
    Paid (Option ℕ) :=
  let n := Q.labelTrials Unit r δ
  Q.observedLabel (Q.lookupTask f τ a) n (fun e => Q.result e ()) (fun e => Q.readPrice n e ())

theorem readCall_cap (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L) :
    Paid.Bound (Q.readCall δ f τ a) (Q.labelCap Unit r δ) := by
  simpa only [one_mul, readCall] using Q.observedLabel_cap (Q.lookupTask f τ a) δ
    (fun e => Q.result e ()) _ (Q.readBill_spec r (Q.labelTrials Unit r δ) ()).2

theorem readCall_good (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ)
    (f : V ↪ Bits r) (τ : Fin L → Seed r) (a : Code r L) :
    Paid.Meets (Q.readCall δ f τ a) (TagLookup f G Q.c τ a Q.root)
      (Q.labelBudget r (Q.labelTrials Unit r δ)) δ := by
  simpa only [Nat.cast_one,one_mul,readCall] using
    Q.observedLabel_good hQ δ hδ (Q.lookupTask f τ a) (fun _ => ⟨le_rfl, Reachable.rfl⟩)
      (fun e => Q.result e ()) _ (Q.readBill_spec r (Q.labelTrials Unit r δ) ()).2
      (P := TagLookup f G Q.c τ a Q.root) (by
        intro e he
        obtain ⟨_,_,_,_,h,_⟩ := he ()
        exact h)

def codeCall (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (u v : V)
    (U D : ℕ) : Paid (Option (Code r L)) :=
  let j := widthExp r (64*U)
  let n := Q.labelTrials (TagId r L) r δ
  Q.observedLabel (Q.tagTask f u v τ j) n (fun e => encode j U D (Q.replies e))
    (Q.codeBill j U D n)

theorem codeCall_cap (δ : ℝ) (f : V ↪ Bits r) (τ : Fin L → Seed r) (u v : V) (U D : ℕ) :
    Paid.Bound (Q.codeCall δ f τ u v U D) (3*L*Q.labelCap (TagId r L) r δ) := by
  let j := widthExp r (64*U)
  exact Q.observedLabel_cap (Q.tagTask f u v τ j) δ
    (fun e => encode j U D (Q.replies e)) _ (Q.codeBill_spec j U D _ L).2

/-- Only the chosen code or skip is returned. A compatible family of
threshold replies exists *after* observing it. -/
theorem codeCall_good (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ)
    (f : V ↪ Bits r) (τ : Fin L → Seed r) (hL : 0 < L)
    (u v : V) (hu : G.Reachable Q.root u) (U D : ℕ) :
    Paid.Meets (Q.codeCall δ f τ u v U D)
      (fun z => ∃ a : Fin L → Replies,
        (∀ i, GraphReplies f Q.c G Q.root u v (τ i) (widthExp r (64*U)) (a i)) ∧
        z = encode (widthExp r (64*U)) U D a)
      ((3*L:ℕ)*Q.labelBudget r (Q.labelTrials (TagId r L) r δ)) δ := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let j := widthExp r (64*U)
  let n := Q.labelTrials (TagId r L) r δ
  refine Q.observedLabel_good hQ δ hδ (Q.tagTask f u v τ j) (Q.tag_supported f u v hu τ j)
    (fun e => encode j U D (Q.replies e)) _ (Q.codeBill_spec j U D n L).2 ?_
  intro e he
  exact ⟨Q.replies e,Q.replies_correct f u v hu τ j n e he,rfl⟩

end PathPrinting.Forest.Search
