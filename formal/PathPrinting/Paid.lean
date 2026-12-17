module

public import PathPrinting.KernelRisk

@[expose] public section
noncomputable section
namespace PathPrinting

open Confidence

/-- Joint law of a reply and an observed nonnegative integer charge.
Sequential composition draws the second law after seeing the reply. -/
abbrev Paid (A : Type) := PMF (A × ℕ)

namespace Paid
variable {A B : Type} {p : Paid A} {f : A → Paid B} {P : A → Prop} {R : B → Prop}
  {t s δ ε : ℝ} {M N : ℕ}

def ret (x : A) : Paid A := PMF.pure (x,0)

def seq (p : Paid A) (f : A → Paid B) : Paid B :=
  p.bind fun a => (f a.1).map (fun b => (b.1,a.2+b.2))

def Meets (p : Paid A) (P : A → Prop) (t δ : ℝ) :=
  miss p (fun y => P y.1 ∧ (y.2:ℝ) ≤ t) ≤ δ

def Bound (p : Paid A) (M : ℕ) := ∀ y ∈ p.support, y.2 ≤ M

theorem ret_meets {a : A} (ha : P a) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    Meets (ret a) P t δ := by
  unfold Meets ret
  rw [miss_pure ⟨ha,by simpa using ht⟩]
  exact hδ

theorem ret_bound (x : A) (N : ℕ) : Bound (ret x) N := by
  intro y hy
  have : y = (x,0) := by simpa [ret] using hy
  rw [this]; exact Nat.zero_le _

theorem Meets.weaken {P' : A → Prop} (hp : Meets p P t δ)
    (h : ∀ a, P a → P' a) (ht : t ≤ s) (hδ : δ ≤ ε) : Meets p P' s ε := by
  apply le_trans _ (le_trans hp hδ)
  exact miss_mono (fun a ha => ⟨h a.1 ha.1,ha.2.trans ht⟩)

/-- Charge the sum and stop the error analysis at the first incorrect
or expensive answer. The next law needs a bound only on good branches. -/
theorem Meets.seq (hp : Meets p P t δ) (he : 0 ≤ ε)
    (hf : ∀ a, P a → Meets (f a) R s ε) : Meets (Paid.seq p f) R (t+s) (δ+ε) := by
  unfold Meets Paid.seq
  refine miss_bind hp he ?_
  rintro ⟨a,u⟩ ⟨ha,hu⟩
  unfold miss
  rw [PMF.toOuterMeasure_map_apply]
  apply le_trans _ (hf a ha)
  change miss (f a) (fun b => R b.1 ∧ ((u + b.2:ℕ):ℝ) ≤ t+s) ≤ _
  apply miss_mono
  rintro b ⟨hb,hv⟩
  exact ⟨hb,by rw [Nat.cast_add]; exact add_le_add hu hv⟩

theorem Bound.seq (hp : Bound p M) (hf : ∀ a, Bound (f a) N) :
    Bound (Paid.seq p f) (M+N) := by
  intro y hy
  obtain ⟨a,ha,hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
  obtain ⟨b,hb',rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  exact Nat.add_le_add (hp _ ha) (hf _ _ hb')

theorem Bound.weaken (hp : Bound p M) (h : M ≤ N) : Bound p N :=
  fun y hy => (hp y hy).trans h

def send (p : Paid A) (g : A → B) : Paid B := p.map fun z => (g z.1,z.2)

theorem Meets.send (hp : Meets p P t δ) {g : A → B} (h : ∀ a, P a → R (g a)) :
    Meets (Paid.send p g) R t δ := by
  unfold Meets Paid.send miss
  rw [PMF.toOuterMeasure_map_apply]
  change miss p (fun y => R (g y.1) ∧ (y.2:ℝ) ≤ t) ≤ δ
  exact (miss_mono (fun y hy => ⟨h _ hy.1,hy.2⟩)).trans hp

theorem Bound.send (hp : Bound p M) (g : A → B) : Bound (Paid.send p g) M := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact hp _ ha

end Paid
end PathPrinting
