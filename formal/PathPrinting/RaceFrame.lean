module

public import PathPrinting.RaceSpace
public import PathPrinting.RaceChoice

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Race
open Ten Spool

variable {V I : Type} {D : SimpleGraph V} {n g j d : ℕ} {R : Rules} {β α : ℝ}

/-- No score row remains at the first dry descent. Keep the main
exponent and clock, remaining trials, cutoff and the ten grant indices. -/
def panel (h : Public R g n β α) (z : (driver R g n).A.Setting)
    (hz : z.1 ≤ (driver R g n).A.b.K) (m : ℕ) (hm : m ≤ (driver R g n).A.b.count)
    (w : ℕ) (v : Coupons n) : Panel n :=
  let he : 10+(driver R g n).A.b.K+(driver R g n).A.P.exponent ≤ 5*size n :=
    (le_max_right _ _).trans h.shot_range
  (⟨z.1,by omega⟩,z.2,⟨m,Nat.lt_succ_of_le (hm.trans h.batch_bound)⟩,Board.clip _ w,v)

def setting (R : Rules) (g : ℕ) (t : Panel n) : (driver R g n).A.Setting :=
  (t.1.val,t.2.1)

theorem panel_read (h : Public R g n β α) (z : (driver R g n).A.Setting)
    (hz : z.1 ≤ (driver R g n).A.b.K) (m : ℕ) (hm : m ≤ (driver R g n).A.b.count)
    (w : ℕ) (v : Coupons n) :
    let t := panel h z hz m hm w v
    setting R g t = z ∧ t.2.2.1.val = m ∧ redeem R g n t.2.2.2.2 = redeem R g n v ∧
      ∀ L (a : Fin (size n^200+1)),
        Board.atMost (size n^200) L t.2.2.2.1.val a.val = Board.atMost (size n^200) L w a.val :=
  ⟨rfl,rfl,rfl,fun _ _ => Board.atMost_clip ..⟩

def tags (z : Pair D I) (phase : Option (Stub n)) : Duel V I n :=
  (z.1.val,z.2.val,phase)

/-- `none` is the first child. `some none` is the second after a
failed first verification, and must still delete the second edge. -/
def edge (z : Pair D I) (phase : Option (Stub n)) : D.edgeSet :=
  (read (if phase.isSome then z.2 else z.1)).1.1

def endpoints (p : Duel V I n) : V × V :=
  (if p.2.2.isSome then p.2.1 else p.1).1

def dropEdge (p : Duel V I n) : Sym2 V := s((endpoints p).1,(endpoints p).2)

theorem drop_tags (z : Pair D I) (phase : Option (Stub n)) :
    dropEdge (tags z phase) = (edge z phase).val := by
  cases phase <;> rfl

def widen (hj : j ≤ d) (s : State V I j) : State V I d :=
  ⟨s.active,s.stack,s.fits.trans hj⟩

theorem fuel_le (hj : j ≤ d) : Script.fuel j+2 ≤ Script.fuel d+2 := by
  rw [Script.fuel_eq,Script.fuel_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)

def shelve (hj : j ≤ d) (s : State V I j) (i : Fin (Script.fuel j+2))
    (b : Verifier.Bank V n) (p : Panel n) (z : Pair D I) (phase : Option (Stub n)) :
    Shelf V I n d :=
  (pack (some (widen hj s)),i.castLE (fuel_le hj),⟨j,Nat.lt_succ_of_le hj⟩,b,p,tags z phase)

def frames (u : Shelf V I n d) : List (Spool.Frame V I) :=
  ((restore u.1).map State.stack).getD []

def duelData (u : Shelf V I n d) : Duel V I n := u.2.2.2.2.2

theorem shelve_read (hj : j ≤ d) (s : State V I j) (i : Fin (Script.fuel j+2))
    (b : Verifier.Bank V n) (p : Panel n) (z : Pair D I) (phase : Option (Stub n)) :
    let u := shelve hj s i b p z phase
    restore u.1 = some (widen hj s) ∧ u.2.1.val = i.val ∧ u.2.2.1.val = j ∧
      u.2.2.2.1 = b ∧ u.2.2.2.2.1 = p ∧ duelData u = tags z phase :=
  ⟨restore_pack (some (widen hj s)),rfl,rfl,rfl,rfl,rfl⟩

theorem frames_shelve (hj : j ≤ d) (s : State V I j) (i : Fin (Script.fuel j+2))
    (b : Verifier.Bank V n) (p : Panel n) (z : Pair D I) (phase : Option (Stub n)) :
    frames (shelve hj s i b p z phase) = s.stack := by
  rw [frames,(shelve_read hj s i b p z phase).1]
  rfl

end PathPrinting.Electrical.Race
