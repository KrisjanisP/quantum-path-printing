module

public import PathPrinting.RequestTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Recipe

variable {P : Pricing} {X : Type}

def compact : Recipe P X → Recipe P X
  | .stop x => .stop x
  | .reserve 0 t => compact t
  | .reserve (w + 1) t => .reserve (w + 1) (compact t)
  | .ask p w ok k => .ask p w ok (fun x => compact (k x))

theorem compact_law (r : Recipe P X) : r.compact.law = r.law := by
  induction r with
  | stop => rfl
  | reserve w t ih =>
    cases w with
    | zero =>
      change t.compact.law = (Paid.ret ()).seq (fun _ => t.law)
      rw [Paid.ret_seq, ih]
    | succ w => simp [compact, law, ih]
  | ask p w ok k ih => simp [compact, law, ih]

theorem compact_within (r : Recipe P X) (m : ℕ) (h : r.Within m) :
    r.compact.Within m := by
  induction r generalizing m with
  | stop => trivial
  | reserve w t ih =>
    cases w with
    | zero => simpa [compact, Within] using ih m h.2
    | succ w => exact ⟨h.1, ih _ h.2⟩
  | ask p w ok k ih => exact ⟨h.1, fun x => ih x _ (h.2 x)⟩

theorem compact_branch (r : Recipe P X) {x : X} {l : List ℕ} {v : ℕ}
    (h : Branch r.compact x l v) : Branch r x l v := by
  induction r generalizing x l v with
  | stop => simpa [compact] using h
  | reserve w t ih =>
    cases w with
    | zero =>
      have ht := ih h
      simpa using Branch.reserve 0 ht
    | succ w =>
      cases h with
      | reserve _ h => exact .reserve _ (ih h)
  | ask p w ok k ih =>
    cases h with
    | ask _ _ _ _ b h => exact .ask p w ok k b (ih b h)

/-- Structural path length counts each executed node, including the stop. -/
inductive Steps : Recipe P X → X → List ℕ → ℕ → ℕ → Prop where
  | stop (x : X) : Steps (.stop x) x [] 0 1
  | reserve {t : Recipe P X} {x : X} {l : List ℕ} {v n : ℕ}
      (w : ℕ) (h : Steps t x l v n) : Steps (.reserve w t) x l (w + v) (n + 1)
  | ask {Y : Type} (p : PMF Y) (w : ℕ) (ok : P Y p w)
      (k : Y → Recipe P X) (b : Y) {x : X} {l : List ℕ} {v n : ℕ}
      (h : Steps (k b) x l v n) :
      Steps (.ask p w ok k) x (w :: l) (w + v) (n + 1)

theorem Steps.branch {r : Recipe P X} {x : X} {l : List ℕ} {v n : ℕ}
    (h : Steps r x l v n) : Branch r x l v := by
  induction h with
  | stop x => exact .stop x
  | reserve w h ih => exact .reserve w ih
  | ask p w ok k b h ih => exact .ask p w ok k b ih

theorem Branch.steps {r : Recipe P X} {x : X} {l : List ℕ} {v : ℕ}
    (h : Branch r x l v) : ∃ n, Steps r x l v n := by
  induction h with
  | stop x => exact ⟨1, .stop x⟩
  | reserve w h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .reserve w hn⟩
  | ask p w ok k b h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .ask p w ok k b hn⟩

def NoZeroReserve : Recipe P X → Prop
  | .stop _ => True
  | .reserve w t => 0 < w ∧ NoZeroReserve t
  | .ask _ _ _ k => ∀ x, NoZeroReserve (k x)

theorem compact_noZeroReserve (r : Recipe P X) : NoZeroReserve r.compact := by
  induction r with
  | stop => trivial
  | reserve w t ih =>
    cases w with
    | zero => exact ih
    | succ w => exact ⟨Nat.zero_lt_succ _, ih⟩
  | ask p w ok k ih => exact ih

theorem Steps.bound {r : Recipe P X} {x : X} {l : List ℕ} {v n : ℕ}
    (h : Steps r x l v n) (hr : NoZeroReserve r) :
    n ≤ 1 + v + l.count 0 := by
  induction h with
  | stop => simp
  | reserve w h ih =>
    have := ih hr.2
    have hw := hr.1
    omega
  | ask p w ok k b h ih =>
    have ht := ih (hr b)
    by_cases hw : w = 0
    · subst w
      simp only [List.count_cons_self, Nat.zero_add]
      omega
    · have hp : 0 < w := Nat.pos_of_ne_zero hw
      simp only [List.count_cons]
      omega

theorem compact_steps_bound (r : Recipe P X) {x : X} {l : List ℕ} {v n : ℕ}
    (h : Steps r.compact x l v n) :
    n ≤ 1 + v + l.count 0 ∧ Branch r x l v :=
  ⟨h.bound (compact_noZeroReserve r), compact_branch r h.branch⟩

end PathPrinting.Recipe
