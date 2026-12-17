module

public import PathPrinting.TimerLogic

@[expose] public section
namespace PathPrinting.Timetable
open Timer.Chip

variable {P : Pricing} {A B : Type} {d n w : ℕ}
  (c : Design n (w+1)) (m : ℕ)

/-- Every guard uses the answer bit and (on failure) the residual word.
Neither a decoded clock nor a saved deadline is a controller input. The
external counter adds the actual lengths of the two serial blocks. -/
def wired {d : ℕ} {A : Type} (r : Timetable P d A) (a : Memory n (w+1)) (j : ℕ)
    (k : Option A → Memory n (w+1) → ℕ → Recipe P B) : Recipe P B :=
  match r with
  | .done v => k (some v) a j
  | .gap u r =>
    if u = 0 then .reserve 0 (wired r a j k)
    else
      let x := immediate w m u
      let v := c.exec .spend x a
      let i := j+c.writes .spend x a
      if answer v then .reserve u (wired r v i k)
      else .reserve (residual v) (k none v i)
  | .ask p u ok f =>
    if u = 0 then .ask p u ok fun z => wired (f z) a j k
    else
      let x := immediate w m u
      let v := c.exec .spend x a
      let i := j+c.writes .spend x a
      if answer v then .ask p u ok fun z => wired (f z) v i k
      else .reserve (residual v) (k none v i)
  | .call _ u child next =>
    let x := immediate w m 1
    let v := c.exec .spend x a
    let i := j+c.writes .spend x a
    if answer v then
      let y := immediate w m u
      .reserve 1 (wired child (c.exec .push y v) (i+c.writes .push y v)
        fun z q l =>
          let s := c.exec .pop 0 q
          let l' := l+c.writes .pop 0 q
          if z.isSome || answer s then wired (next z) s l' k else k none s l')
    else .reserve (residual v) (k none v i)

variable {m : ℕ}

/-- Simulation with arbitrary continuations. A return must work for
every compatible live bank, with no restriction on the other side. -/
theorem wired_eq (r : Timetable P d A) (hm : m < 2^w) {b t e : ℕ} {s : Stack}
    {a : Memory n (w+1)} (hs : Holds a t e b s) (ht : t ≤ e) (he : e ≤ m)
    (hb : b+d ≤ n) (base i : ℕ)
    (k : Option A → Memory n (w+1) → ℕ → Recipe P B) (g : Option A → ℕ → ℕ → Recipe P B)
    (hk : ∀ z u j v, u ≤ e → Holds v u e b s → k z v (base+rate n (w+1)*j) = g z u j) :
    r.wired c m a (base+rate n (w+1)*i) k = r.eval t e i g := by
  induction r generalizing b t e s a i with
  | done z => exact hk _ _ _ a ht hs
  | gap u q ih | ask p u ok q ih =>
    by_cases hz : u = 0
    · subst u
      simp only [wired,eval,Nat.add_zero,ht,↓reduceIte,Nat.zero_min]
      first
      | exact congrArg (Recipe.reserve _) (ih hs ht he hb i k g hk)
      | exact congrArg (Recipe.ask _ _ _) (funext fun x => ih x hs ht he hb i k g hk)
    obtain ⟨hf,hr,hv⟩ := hs.spend c ht he hm u
    have hu : min u 1 = 1 := Nat.min_eq_right (by omega)
    by_cases h : t+u ≤ e
    · rw [Nat.min_eq_left h] at hv
      simp only [wired,eval,hz,hf,decide_eq_true_eq,h,↓reduceIte,hu,c.writes_eq,
        show base+rate n (w+1)*i+rate n (w+1) = base+rate n (w+1)*(i+1) by ring]
      first
      | exact congrArg (Recipe.reserve _) (ih hv h he hb (i+1) k g hk)
      | exact congrArg (Recipe.ask _ _ _) (funext fun x => ih x hv h he hb (i+1) k g hk)
    · rw [Nat.min_eq_right (by omega)] at hv
      simp only [wired,eval,hz,hf,decide_eq_true_eq,h,↓reduceIte,hr,c.writes_eq,
        show base+rate n (w+1)*i+rate n (w+1) = base+rate n (w+1)*(i+1) by ring,
        hk none e (i+1) _ le_rfl hv]
  | call hj u child next ih ih' =>
    obtain ⟨hf,hr,hv⟩ := hs.spend c ht he hm 1
    by_cases h : t+1 ≤ e
    · rw [Nat.min_eq_left h] at hv
      have hd := hv.push c h he hm u
      have hl : t+1 + min u (e-(t+1)) ≤ e := by omega
      simp only [wired,eval,hf,decide_eq_true_eq,h,↓reduceIte,c.writes_eq,
        show base+rate n (w+1)*i+rate n (w+1)+rate n (w+1) =
          base+rate n (w+1)*(i+2) by ring]
      apply congrArg (Recipe.reserve 1)
      apply ih hd (by omega) (hl.trans he) (by omega)
      intro z v j a' hle ha'
      obtain ⟨hu,hp⟩ := ha'.pop c (by omega)
      rw [hu,show base+rate n (w+1)*j+rate n (w+1) = base+rate n (w+1)*(j+1) by ring]
      split
      · exact ih' z hp (hle.trans hl) he hb (j+1) k g hk
      · exact hk _ _ _ _ (hle.trans hl) hp
    · rw [Nat.min_eq_right (by omega)] at hv
      simp only [wired,eval,hf,decide_eq_true_eq,h,↓reduceIte,hr,c.writes_eq,
        show base+rate n (w+1)*i+rate n (w+1) = base+rate n (w+1)*(i+1) by ring,
        hk none e (i+1) _ le_rfl hv]

end PathPrinting.Timetable
