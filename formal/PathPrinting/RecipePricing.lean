module

public import PathPrinting.ScanBits

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Recipe
variable {U P : Pricing} {A : Type}

def Permits (P : Pricing) : Recipe U A → Prop
  | .stop _ => True
  | .reserve _ t => t.Permits P
  | .ask p w _ next => P _ p w ∧ ∀ x, (next x).Permits P

def lift (t : Recipe U A) (h : t.Permits P) : Recipe P A :=
  match t with
  | .stop a => .stop a
  | .reserve w t => .reserve w (lift t h)
  | .ask p w _ next => .ask p w h.1 (fun x => lift (next x) (h.2 x))

theorem lift_law (t : Recipe U A) (h : t.Permits P) : (lift t h).law = t.law := by
  induction t with
  | stop => rfl
  | reserve w t ih =>
    change Paid.seq _ (fun _ => (lift t h).law) = Paid.seq _ (fun _ => t.law)
    rw [ih h]
  | ask p w ok next ih => simp only [lift, law, ih]

theorem trim_permits (t : Recipe U A) (h : t.Permits P) (m : ℕ) :
    (t.trim m).Permits P := by
  induction t generalizing m with
  | stop => trivial
  | reserve w t ih =>
    by_cases hw : w ≤ m
    · simpa [trim, hw, Permits] using ih h (m-w)
    · simp [trim, hw, Permits]
  | ask p w ok next ih =>
    by_cases hw : w ≤ m
    · simpa only [trim, hw, ↓reduceIte, Permits] using
        And.intro h.1 (fun x => ih x (h.2 x) (m-w))
    · simp [trim, hw, Permits]

theorem lift_trim (t : Recipe U A) (h : t.Permits P) (m : ℕ) :
    (lift t h).trim m = lift (t.trim m) (trim_permits t h m) := by
  induction t generalizing m with
  | stop => rfl
  | reserve w t ih =>
    by_cases hw : w ≤ m
    · simp only [lift, trim, hw, ↓reduceIte]
      exact congrArg (Recipe.reserve w) (ih h (m-w))
    · simp [lift, trim, hw]
  | ask p w ok next ih => by_cases hw : w ≤ m <;> simp [lift, trim, hw, ih]

theorem lift_stores (t : Recipe U A) (h : t.Permits P) {N : ℕ} (hs : t.Stores N) :
    (lift t h).Stores N := by
  obtain ⟨W, hw, hc⟩ := hs
  let V := W.filter (fun t => t.Permits P)
  let f : {t // t ∈ V} → Recipe P A := fun t => lift t.1 ((Finset.mem_filter.mp t.2).2)
  let W' := V.attach.image f
  have cover : ∀ t : Recipe U A, ∀ h : t.Permits P,
      t.Covered W → (lift t h).Covered W' := by
    intro t
    induction t with
    | stop a =>
      intro h hc
      simp only [lift, Covered]
      exact Finset.mem_image.mpr ⟨⟨.stop a, Finset.mem_filter.mpr ⟨hc, h⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    | reserve w t ih =>
      intro h hc
      simp only [lift, Covered]
      refine ⟨Finset.mem_image.mpr ⟨⟨.reserve w t, Finset.mem_filter.mpr ⟨hc.1, h⟩⟩,
        Finset.mem_attach _ _, rfl⟩, ih h hc.2⟩
    | ask p w ok next ih =>
      intro h hc
      simp only [lift, Covered]
      refine ⟨Finset.mem_image.mpr ⟨⟨.ask p w ok next, Finset.mem_filter.mpr ⟨hc.1, h⟩⟩,
        Finset.mem_attach _ _, rfl⟩, ?_⟩
      intro x hx
      exact ih x (h.2 x) (hc.2 x hx)
  refine ⟨W', ?_, cover t h hc⟩
  calc
    W'.card ≤ V.attach.card := Finset.card_image_le
    _ = V.card := Finset.card_attach
    _ ≤ W.card := Finset.card_filter_le _ _
    _ ≤ N := hw

theorem lift_pricing {t : Recipe U A} {P : Pricing} (h : t.Permits P) {u : ℕ}
    (ht : ∀ m, m < 2^(400*u) → t.LocalPlan t.law m (910*u)) :
    ∃ t' : Recipe P A, t'.law = t.law ∧
      ∀ m, m < 2^(400*u) → t'.LocalPlan t.law m (910*u) := by
  refine ⟨lift t h, lift_law t h, ?_⟩
  intro m hm
  apply localPlan_of (lift_law t h)
  rw [lift_trim]
  exact lift_stores _ _ (ht m hm).2.2

end PathPrinting.Recipe

namespace PathPrinting.Dialogue
variable {P U : Pricing} {Ω A : Type} {q : Menu Ω}

theorem direct_permits (t : Dialogue q A) (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, U (q.Answer i) (law i) (q.price i)) (price : A → ℕ) (s : ℕ)
    (hp : ∀ i, P (q.Answer i) (law i) (q.price i)) :
    (t.direct law ok price s).Permits P := by
  induction t generalizing s with
  | stop => trivial
  | ask i next ih => exact ⟨hp i, fun x => ih x _⟩

theorem paying_permits (t : Dialogue q A) (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, U (q.Answer i) (law i) (q.price i))
    (extra : ∀ i, q.Answer i → ℕ)
    (hp : ∀ i, P (q.Answer i) (law i) (q.price i)) :
    (t.paying law ok extra).Permits P := by
  induction t with
  | stop => trivial
  | ask i next ih => exact ⟨hp i, fun x => ih x⟩

end PathPrinting.Dialogue
