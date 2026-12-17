module

public import PathPrinting.ArborRecord

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}

/-- Accounting for the entire supported history. The last column counts
one-bit writes by the six-word arithmetic blocks, including every reset.
It does not include generation of the block descriptions. -/
structure Billed (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Receipt n)) : Prop where
  law : p.send Prod.fst = streamProgram hr a (seats n D) K M
  support : ∀ y ∈ p.support,
    Accounted a l y.2 y.1.report ∧ y.2 ≤ deadline (population n) K M ∧
    Retained hr ha D K M (y.1.report.journal,y.2) ∧ (y.2:ℝ) ≤ cap+1 ∧
    y.1.2.2 ≤ pencil (digits n)*y.1.report.2.1.2 ∧ y.1.Pays a l (cap+1)
  success : G.dist s t ≤ K →
    p.Meets (fun z => Printed G s t z.1 ∧ z.Pays a l (price (G.dist s t)))
      (price (G.dist s t)) δ

variable {A : Type} [DecidableEq A] (C : Console s t ha D)
  (e : Engines) (d : Dirty s t ha D) {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {O : A → Word r} {m : Scratch (digits n)} {hne : s ≠ t}
  {h : Powered s t ha B O m hne} (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)

theorem Priced.bill {price : ℕ → ℝ} {cap δ : ℝ}
    (v : Priced hr ha D l K M price cap δ (print s t ha B O m hne h K M)) :
    Billed hr ha D l K M price cap δ (receipt C e d B O m hne h hk hm) := by
  have ho := v.observe C hk hm
  have he := receipt_listen C e d B O m hne h hk hm
  have bound := receipt_pencil C e d B O m hne h hk hm
  refine ⟨?_,?_,?_⟩
  · have hl := ho.law
    rw [← he,Paid.send_send] at hl
    exact hl
  · intro y hy
    have hy' : (y.1.report,y.2) ∈ (listen C B O m hne h hk hm).support := by
      rw [← he]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
    obtain ⟨hf,hw,hp,ht,hs⟩ := ho.support _ hy'
    exact ⟨hf,hw,hp,ht,bound y hy,Receipt.pays hs (bound y hy)⟩
  · intro hK
    have hg := ho.success hK
    rw [← he,Paid.meets_send_iff] at hg
    refine le_trans (Confidence.miss_support ?_) hg
    rintro y hy ⟨⟨hp,hs⟩,ht⟩
    exact ⟨⟨hp,Receipt.pays hs (bound y hy)⟩,ht⟩

theorem Billed.writes {price : ℕ → ℝ} {cap δ : ℝ} {p : Paid (Receipt n)}
    (v : Billed hr ha D l K M price cap δ p) (y) (hy : y ∈ p.support) :
    y.1.2.2 ≤ 2420000000*(digits n)^5*y.2 := by
  obtain ⟨hs,_,_,_,hc,_⟩ := v.support y hy
  exact hc.trans ((Nat.mul_le_mul_left _ hs.pulses).trans_eq (by unfold pencil; ring))

end PathPrinting.Forest.Arbor
