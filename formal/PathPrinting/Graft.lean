module

public import PathPrinting.PlanLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Recipe

open scoped Classical
variable {P : Pricing} {X Y : Type} {t : Recipe P X} {f : X → Recipe P Y}
  {W : Finset (Recipe P X)} {U : Finset (Recipe P Y)}

theorem Covered.follow (h : t.Covered W) (hw : ∀ s ∈ W, s.follow f ∈ U)
    (hf : ∀ x w, (x,w) ∈ t.law.support → (f x).Covered U) :
    (t.follow f).Covered U := by
  induction t with
  | stop x =>
    exact hf x 0 (by simp [law, Paid.ret])
  | reserve price t ih =>
    refine ⟨hw _ h.1, ih h.2 (fun x w hx => hf x (price + w) ?_)⟩
    rw [law, Paid.seq]
    apply (PMF.mem_support_bind_iff _ _ _).2
    refine ⟨((), price), by simp, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨(x,w), hx, rfl⟩
  | ask p price ok k ih =>
    refine ⟨hw _ h.1, fun a ha => ih a (h.2 a ha) (fun x w hx => hf x (price + w) ?_)⟩
    rw [law, Paid.seq]
    apply (PMF.mem_support_bind_iff _ _ _).2
    refine ⟨(a, price), ?_, ?_⟩
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨(x,w), hx, rfl⟩

theorem Within.mono {w m : ℕ} (h : t.Within w) (hm : w ≤ m) : t.Within m := by
  induction t generalizing w m with
  | stop => trivial
  | reserve price t ih =>
    have hp := h.1
    exact ⟨by omega, ih h.2 (by omega)⟩
  | ask p price ok k ih =>
    have hp := h.1
    exact ⟨by omega, fun x => ih x (h.2 x) (by omega)⟩

theorem Within.follow {w m : ℕ} (h : t.Within w) (hm : w ≤ m)
    (hf : ∀ x, (f x).Within (m-w)) : (t.follow f).Within m := by
  induction t generalizing w m with
  | stop x =>
    change (f x).Within m
    exact (hf x).mono (by omega)
  | reserve price t ih =>
    have hp := h.1
    refine ⟨by omega, ih (w := w-price) (m := m-price) h.2 (by omega) ?_⟩
    intro x
    apply (hf x).mono
    omega
  | ask p price ok k ih =>
    have hp := h.1
    refine ⟨by omega, fun x => ih x (w := w-price) (m := m-price) (h.2 x) (by omega) ?_⟩
    intro a
    apply (hf a).mono
    omega

theorem Covered.subset_within (h : t.Covered W) {m : ℕ} (hm : t.Within m) :
    t.Covered (W.filter (fun r => r.Within m)) := by
  have aux : ∀ (t : Recipe P X) (b : ℕ), t.Covered W → t.Within b → b ≤ m →
      t.Covered (W.filter (fun r => r.Within m)) := by
    intro t
    induction t with
    | stop x =>
      intro b h hb hbm
      exact Finset.mem_filter.mpr ⟨h, hb.mono hbm⟩
    | reserve price t ih =>
      intro b h hb hbm
      exact ⟨Finset.mem_filter.mpr ⟨h.1, hb.mono hbm⟩,
        ih _ h.2 hb.2 (by omega)⟩
    | ask p price ok k ih =>
      intro b h hb hbm
      exact ⟨Finset.mem_filter.mpr ⟨h.1, hb.mono hbm⟩,
        fun x hx => ih x _ (h.2 x hx) (hb.2 x) (by omega)⟩
  exact aux t m h hm (le_refl m)

end PathPrinting.Recipe
