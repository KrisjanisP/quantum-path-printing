module

public import PathPrinting.RequestDeadline

@[expose] public section
noncomputable section
namespace PathPrinting

/-- Two additive measurements, invisible to both the request
continuation and the writer. Each request covers their sum. -/
structure Observer (P : Pricing) where
  read : ∀ {X : Type} {p : PMF X} {w : ℕ}, P X p w → PMF (X × ℕ × ℕ)
  law : ∀ {X : Type} {p : PMF X} {w : ℕ} (ok : P X p w), (read ok).map Prod.fst = p
  bound : ∀ {X : Type} {p : PMF X} {w : ℕ} (ok : P X p w),
    ∀ z ∈ (read ok).support, z.2.1 + z.2.2 ≤ w

namespace Observer

variable {P : Pricing} {A : Type} (D : Observer P)

abbrev Log (A : Type) := Paid (A × ℕ × ℕ)

def add (c : ℕ × ℕ) (w : ℕ) (z : (A × ℕ × ℕ) × ℕ) : (A × ℕ × ℕ) × ℕ :=
  ((z.1.1,c.1+z.1.2.1,c.2+z.1.2.2),w+z.2)

def watch : Recipe P A → Log A
  | .stop a => Paid.ret (a,0,0)
  | .reserve w t => (watch t).map (add (0,0) w)
  | .ask _ w ok k => (D.read ok).bind fun z => (watch (k z.1)).map (add z.2 w)

theorem watch_law (t : Recipe P A) : (D.watch t).send Prod.fst = t.law := by
  induction t with
  | stop a => simp [watch,Paid.send,Paid.ret,Recipe.law,PMF.pure_map]
  | reserve w t ih =>
    rw [watch,Recipe.law,← ih,Paid.seq,PMF.pure_bind]
    simp only [Paid.send,PMF.map_comp,Function.comp_def,add]
  | ask p w ok k ih =>
    rw [watch,Recipe.law,Paid.seq,ticket,PMF.bind_map,Paid.send,PMF.map_bind]
    conv => rhs; lhs; rw [← D.law ok]
    rw [PMF.bind_map]
    congr 1
    funext z
    simp only [← ih,Paid.send,PMF.map_comp,Function.comp_def,add]

def Covered (p : Log A) (m : ℕ) :=
  ∀ z ∈ p.support, z.1.2.1 + z.1.2.2 ≤ z.2 ∧ z.2 ≤ m

theorem add_bound {p : Log A} {m w : ℕ} {c : ℕ × ℕ}
    (h : Covered p (m-w)) (hc : c.1+c.2 ≤ w) (hw : w ≤ m) :
    Covered (p.map (add c w)) m := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨hi,hj⟩ := h _ hy
  simp only [add]
  omega

theorem watch_bound (t : Recipe P A) {m : ℕ} (h : t.Within m) :
    Covered (D.watch t) m := by
  induction t generalizing m with
  | stop a =>
    intro z hz
    obtain rfl : z = ((a,0,0),0) := by simpa [watch,Paid.ret] using hz
    exact ⟨le_rfl,Nat.zero_le _⟩
  | reserve w t ih => exact add_bound (ih h.2) (Nat.zero_le _) h.1
  | ask p w ok k ih =>
    intro z hz
    obtain ⟨a,ha,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact add_bound (ih _ (h.2 a.1)) (D.bound ok a ha) h.1 _ hz

end Observer
end PathPrinting
