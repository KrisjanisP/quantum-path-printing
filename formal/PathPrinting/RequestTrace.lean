module

public import PathPrinting.TrimRecipe

@[expose] public section
noncomputable section
namespace PathPrinting.Recipe

variable {P : Pricing} {X : Type}

/-- A structural execution trace, including replies of zero probability. -/
inductive Branch : Recipe P X → X → List ℕ → ℕ → Prop where
  | stop (x : X) : Branch (.stop x) x [] 0
  | reserve {t : Recipe P X} {x : X} {l : List ℕ} {v : ℕ}
      (w : ℕ) (h : Branch t x l v) : Branch (.reserve w t) x l (w + v)
  | ask {Y : Type} (p : PMF Y) (w : ℕ) (ok : P Y p w)
      (k : Y → Recipe P X) (b : Y) {x : X} {l : List ℕ} {v : ℕ}
      (h : Branch (k b) x l v) : Branch (.ask p w ok k) x (w :: l) (w + v)

theorem branch_support (r : Recipe P X) (z : X × ℕ) (hz : z ∈ r.law.support) :
    ∃ l, Branch r z.1 l z.2 := by
  induction r generalizing z with
  | stop x =>
    have he : z = (x, 0) := by simpa [law, Paid.ret] using hz
    subst z
    exact ⟨[], .stop x⟩
  | reserve w t ih =>
    rw [law, Paid.seq] at hz
    obtain ⟨a, ha, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have he : a = ((), w) := by simpa using ha
    subst a
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨l, hl⟩ := ih u hu
    exact ⟨l, .reserve w hl⟩
  | ask p w ok k ih =>
    rw [law, Paid.seq] at hz
    obtain ⟨a, ha, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (by simpa [ticket] using ha)
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨l, hl⟩ := ih b u hu
    exact ⟨w :: l, .ask p w ok k b hl⟩

theorem Branch.cost {r : Recipe P X} {x : X} {l : List ℕ} {w m : ℕ}
    (h : Branch r x l w) (hm : r.Within m) : l.sum ≤ w ∧ w ≤ m := by
  induction h generalizing m with
  | stop => simp
  | reserve w h ih =>
    obtain ⟨hw, ht⟩ := hm
    obtain ⟨hs, hc⟩ := ih ht
    omega
  | ask p w ok k b h ih =>
    obtain ⟨hw, ht⟩ := hm
    obtain ⟨hs, hc⟩ := ih (ht b)
    simp only [List.sum_cons]
    omega

theorem Branch.paid {r : Recipe P X} {x : X} {l : List ℕ} {w : ℕ}
    (h : Branch r x l w) : (l.filter (fun j => 0 < j)).length ≤ w := by
  induction h with
  | stop => simp
  | reserve w h ih => omega
  | ask p w ok k b h ih =>
    by_cases hw : 0 < w
    · simp [hw]
      omega
    · simp [hw]
      omega

end PathPrinting.Recipe
