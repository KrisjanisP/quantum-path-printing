module

public import PathPrinting.ArborActive

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D r l K M w : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}

/-- Weight the costs of a threshold step and a request separately.
One turn also accounts for its final halt or return instruction. -/
def Report.cost (a : ℕ) (Q : Tariff) (pulse request : ℕ) (z : Report n) : ℕ :=
  Book.total Q (population n) a z.1.2.length z.journal.2 +
    pulse*z.2.1.2 + request*(z.2.2 + z.journal.2.2.2.2)

def multiplier (u l : ℕ) (Q : Tariff) (pulse request : ℕ) :=
  Q.rate u l + 4 + pulse*(1100*u^2) + request*6

def startup (n a request : ℕ) :=
  overhead n a + request*(9*attempts n (a+2)+4)

theorem Accounted.bound {z : Report n} (hs : Accounted a l w z)
    (Q : Tariff) (pulse request : ℕ) :
    z.cost a Q pulse request ≤
      multiplier (digits n) l Q pulse request*w + startup (population n) a request := by
  have hq : z.2.2 + z.journal.2.2.2.2 ≤ 6*w + (9*attempts (population n) (a+2)+4) := by
    have := hs.calls
    have := hs.fits.ticks
    omega
  exact (Nat.add_le_add (Nat.add_le_add (hs.fits.bound Q) (Nat.mul_le_mul_left pulse hs.pulses))
    (Nat.mul_le_mul_left request hq)).trans_eq (by unfold multiplier startup digits; ring)

def Report.Pays (a l : ℕ) (time : ℝ) (z : Report n) : Prop :=
  (∀ Q, Within a l Q time z.journal) ∧
  ∀ Q pulse request, (z.cost a Q pulse request : ℝ) ≤
    (multiplier (digits n) l Q pulse request:ℝ)*time + startup (population n) a request

theorem Accounted.pays {z : Report n} (hs : Accounted a l w z)
    {time : ℝ} (ht : (w:ℝ) ≤ time) : z.Pays a l time := by
  refine ⟨fun Q => hs.fits.at_price Q ht,fun Q pulse request => ?_⟩
  have hw : (z.cost a Q pulse request:ℝ) ≤
      (multiplier (digits n) l Q pulse request:ℝ)*w + startup (population n) a request := by
    exact_mod_cast hs.bound Q pulse request
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl)

/-- Every quantified tariff here applies to the very same supported
history, including the last request on a rejected turn. -/
structure Observed (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Report n)) : Prop where
  law : p.send Prod.fst = streamProgram hr a (seats n D) K M
  support : ∀ y ∈ p.support,
    Accounted a l y.2 y.1 ∧ y.2 ≤ deadline (population n) K M ∧
    Retained hr ha D K M (y.1.journal,y.2) ∧ (y.2:ℝ) ≤ cap+1 ∧ y.1.Pays a l (cap+1)
  success : G.dist s t ≤ K →
    p.Meets (fun z => Printed G s t z.1 ∧ z.Pays a l (price (G.dist s t)))
      (price (G.dist s t)) δ

variable {A : Type} [DecidableEq A] (C : Console s t ha D)
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  {m : Scratch (digits n)} {hne : s ≠ t} {h : Powered s t ha B O m hne}
  (hk : K ≤ population n) (hm : M ≤ 2*(population n)^2)

theorem Priced.observe {price : ℕ → ℝ} {cap δ : ℝ}
    (v : Priced hr ha D l K M price cap δ (print s t ha B O m hne h K M)) :
    Observed hr ha D l K M price cap δ (listen C B O m hne h hk hm) := by
  have he := listen_print C B O m hne h hk hm
  have project (y) (hy : y ∈ (listen C B O m hne h hk hm).support) :
      (y.1.journal,y.2) ∈ (print s t ha B O m hne h K M).support := by
    rw [← he]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y,hy,rfl⟩
  refine ⟨?_,?_,?_⟩
  · have hl := v.law
    rw [← he,Paid.send_send] at hl
    exact hl
  · intro y hy
    obtain ⟨hf,hw,hp,ht,_⟩ := v.support _ (project y hy)
    have hs := listen_accounted C B O m hne h hk hm y hy hf
    exact ⟨hs,hw,hp,ht,hs.pays ht⟩
  · intro hK
    have hg := v.success hK
    rw [← he,Paid.meets_send_iff] at hg
    refine le_trans (Confidence.miss_support ?_) hg
    rintro y hy ⟨⟨hp,_⟩,ht⟩
    have hs := listen_accounted C B O m hne h hk hm y hy (v.support _ (project y hy)).1
    exact ⟨⟨hp,hs.pays ht⟩,ht⟩

end PathPrinting.Forest.Arbor
