module

public import PathPrinting.SharedRack

@[expose] public section
namespace PathPrinting.Timetable
open Timer

variable {P : Pricing} {A B : Type} {m n d b : ℕ}

/-- Every clock transition reads and rewrites the same `n` cells.
The type index `b` counts occupied cells. The callback of a suspended
parent obtains its deadline and tie bit from the returned store. -/
def drive {d : ℕ} {A : Type} (r : Timetable P d A) (b : ℕ) (h : b+d ≤ n)
    (v : Store m n) (i : ℕ) (k : Option A → Store m n → ℕ → Recipe P B) : Recipe P B :=
  let s := unpack b (by omega) v
  match r with
  | .done a => k (some a) v i
  | .gap w t =>
    if w = 0 then .reserve 0 (drive t b h v i k)
    else if s.fits w then .reserve w (drive t b h ((s.advance w).pack (by omega)) (i+1) k)
    else .reserve (s.limit.val-s.now.val) (k none ((s.set s.limit.val).pack (by omega)) (i+1))
  | .ask p w ok f =>
    if w = 0 then .ask p w ok fun x => drive (f x) b h v i k
    else if s.fits w then .ask p w ok fun x =>
      drive (f x) b h ((s.advance w).pack (by omega)) (i+1) k
    else .reserve (s.limit.val-s.now.val) (k none ((s.set s.limit.val).pack (by omega)) (i+1))
  | .call hj w child next =>
    if s.fits 1 then
      .reserve 1 (drive child (b+1) (by omega) ((s.descend w).pack (by omega)) (i+2)
        fun z u a =>
          let p := (unpack (b+1) (by omega) u).pop
          let v' := p.1.pack (by omega : b ≤ n)
          if z.isSome || p.2 then drive (next z) b h v' (a+1) k else k none v' (a+1))
    else .reserve (s.limit.val-s.now.val) (k none ((s.set s.limit.val).pack (by omega)) (i+1))

theorem drive_eq (r : Timetable P d A) (h : b+d ≤ n) (s : Registers m b)
    (hs : s.now.val ≤ s.limit.val) (i : ℕ)
    (k : Option A → Store m n → ℕ → Recipe P B) (g : Option A → ℕ → ℕ → Recipe P B)
    (hk : ∀ z t a, t ≤ s.limit.val → k z ((s.set t).pack (by omega)) a = g z t a) :
    r.drive b h (s.pack (by omega)) i k = r.eval s.now.val s.limit.val i g := by
  induction r generalizing b i with
  | done a =>
    simpa only [drive,eval,Registers.set_self] using hk (some a) s.now.val i hs
  | gap w t ih | ask p w ok t ih =>
    by_cases hz : w = 0
    · subst w
      simp only [drive,eval,Nat.add_zero,hs,↓reduceIte,Nat.zero_min]
      first
      | exact congrArg (Recipe.reserve _) (ih h s hs i k g hk)
      | exact congrArg (Recipe.ask _ _ _) (funext fun x => ih x h s hs i k g hk)
    have hw1 : min w 1 = 1 := Nat.min_eq_right (by omega)
    by_cases hw : s.now.val+w ≤ s.limit.val
    · simp only [drive,unpack_pack,eval,hz,hw1,s.fits_iff hs,hw,↓reduceIte]
      have hu := s.at_advance hw
      have hv : (s.advance w).limit = s.limit := rfl
      rw [← hu]
      first
      | apply congrArg (Recipe.reserve w); apply ih h _ (by omega)
      | apply congrArg (Recipe.ask _ w _); funext x; apply ih x h _ (by omega)
      intro z u a he
      exact hk z u a he
    · simp only [drive,unpack_pack,eval,hz,s.fits_iff hs,hw,↓reduceIte,hk _ _ _ le_rfl]
  | call hj w child next ih ih' =>
    by_cases hw : s.now.val+1 ≤ s.limit.val
    · simp only [drive,unpack_pack,eval,s.fits_iff hs,hw,↓reduceIte]
      apply congrArg (Recipe.reserve 1)
      have hu := s.descend_now hw w
      have hv := s.descend_limit hw w
      have hl : (s.descend w).limit.val ≤ s.limit.val := by omega
      conv_rhs =>
        arg 3
        rw [← hv]
      conv_rhs =>
        arg 2
        rw [← hu]
      apply ih _ _ (by omega)
      intro z t a he
      simp only [unpack_pack,s.pop_descend hw]
      split
      · have ht : (s.set t).now.val = t := Nat.min_eq_left (by omega)
        conv_rhs => rw [← ht]
        apply ih' z h _ (show (s.set t).now.val ≤ s.limit.val by omega)
        exact fun _ _ _ hle => hk _ _ _ hle
      · exact hk none t _ (he.trans hl)
    · simp only [drive,unpack_pack,eval,s.fits_iff hs,hw,↓reduceIte,hk _ _ _ le_rfl]

def bounded (r : Timetable P d A) (t : Fin (m+1)) :=
  let s : Registers m 0 := ⟨t,⟨m,by omega⟩,Fin.elim0⟩
  r.drive 0 (n := d) (by omega) (s.pack (by omega)) 0 fun z v a => Recipe.stop (z,v.1.val,a)

/-- Exact at all requests, including unused continuations. The observation
counter `a` is external to the timer and cannot influence the next step. -/
theorem bounded_eq (r : Timetable P d A) (t : Fin (m+1)) :
    r.bounded t = r.logged t.val m := by
  unfold bounded logged
  apply drive_eq _ _ _ (show t.val ≤ m by omega)
  intro z u a hu
  change Recipe.stop (z,min u m,a) = Recipe.stop (z,u,a)
  rw [Nat.min_eq_left hu]

end PathPrinting.Timetable
