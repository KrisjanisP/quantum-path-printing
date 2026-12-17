module

public import PathPrinting.RaceWords
public import PathPrinting.RaceReturn
public import PathPrinting.TimerPublic

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Ten Spool Race

/-- Add the active verifier, the outer fuel (still live during private
ticks), and the shared parent array to the active tick and timer. -/
abbrev Suspended (V I : Type) (R : Rules) (g n : ℕ) :=
  let d := 2*(driver R g n).depth
  SerialBanks V I R g n × Verifier.Bank V n × Fin (Script.fuel d+2) × Strip V I n d

def suspendedBits (R : Rules) (n : ℕ) :=
  let d := (box R n).depth
  serialBits R n + (2*size n+3 + (2+d + d*(1630*size n+2*d+14)))

variable {R : Rules} {g n : ℕ} {β α : ℝ} {V I : Type} [Fintype V] [Fintype I]

theorem Ten.Public.suspended_space (h : Public R g n β α)
    (hn : Fintype.card V = n) (hi : Fintype.card I ≤ 2^size n) :
    Fintype.card (Suspended V I R g n) ≤ 2^suspendedBits R n := by
  have hw : n+1 ≤ 2^size n := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) ((logs h.order).1.trans (logs h.order).2.1))
  have hv : Fintype.card V ≤ 2^size n := by omega
  have hd : 2*(driver R g n).depth ≤ (box R n).depth := h.frame_depth
  have hr := strip_card (d := 2*(driver R g n).depth) hv hi hw
  have hf : Fintype.card (Fin (Script.fuel (2*(driver R g n).depth)+2)) ≤
      2^(2+2*(driver R g n).depth) := by
    rw [Fintype.card_fin,Script.fuel_eq,pow_add 2 2]
    exact Nat.mul_le_mul_right _ (by decide)
  apply (card_prod (h.serial_space hn hi)
    (card_prod (Verifier.card_bank n (size n) hv hw) (card_prod hf hr))).trans
  dsimp only [suspendedBits]
  gcongr

/-- A valid chain can be saved and loaded while retaining the complete
active writer, timer scratch and current verifier. -/
theorem Ten.Public.suspend (h : Public R g n β α)
    (hn : Fintype.card V = n) (hi : Fintype.card I ≤ 2^size n) [DecidableEq V]
    {G D : SimpleGraph V} {a f : Fetch V I} {j : ℕ}
    {l : List (Shelf V I n (2*(driver R g n).depth))}
    (ht : Trail G a n (2*(driver R g n).depth) j D f l)
    (x : SerialBanks V I R g n) (b : Verifier.Bank V n)
    (o : Fin (Script.fuel (2*(driver R g n).depth)+2)) :
    Fintype.card (Suspended V I R g n) ≤ 2^suspendedBits R n ∧
      ∃ v : Suspended V I R g n, v.1 = x ∧ v.2.1 = b ∧ v.2.2.1 = o ∧ expand v.2.2.2 = l ∧
        recover G a (expand v.2.2.2) = (D,f) ∧
        ∃ c : Cuts G D, c.edges.length + j ≤ (box R n).depth := by
  obtain ⟨_,c,hc⟩ := ht.resume
  refine ⟨h.suspended_space hn hi,(x,b,o,compress l),rfl,rfl,rfl,ht.expand_compress,?_,c,
    hc.le.trans h.frame_depth⟩
  rw [ht.expand_compress,ht.recover_eq]

namespace Race.Cursor

variable {G D : SimpleGraph V} [DecidableEq V] {a f : Fetch V I} {j : ℕ}
  (cur : Cursor G a n (2*(driver R g n).depth) j D f)
  (s : State V I j) (i : Fin (Script.fuel j+2)) (b : Verifier.Bank V n)
  (o : Fin (Script.fuel (2*(driver R g n).depth)+2)) (x : Scratch R n)

def snapshot : Suspended V I R g n :=
  (((pack (some (widen cur.fits s)),i.castLE (fuel_le cur.fits)),x),b,o,cur.memory)

omit [Fintype V] [Fintype I] in
/-- Every input to `carrierJob` can be saved, regardless of earlier
measurement accuracy. The remaining height is determined by the strip. -/
theorem snapshot_read :
    let m := cur.snapshot s i b o x
    restore m.1.1.1 = some (widen cur.fits s) ∧ m.1.1.2.val = i.val ∧ m.1.2 = x ∧
      m.2.1 = b ∧ m.2.2.1 = o ∧ m.2.2.2 = cur.memory ∧
      recover G a (expand m.2.2.2) = (D,f) ∧
      2*(driver R g n).depth - expense (expand m.2.2.2) = j := by
  refine ⟨restore_pack (some (widen cur.fits s)),rfl,rfl,rfl,rfl,rfl,cur.path.recover_eq,?_⟩
  change 2*(driver R g n).depth - expense (expand cur.memory) = j
  have := cur.path.depth.2.1
  omega

end Race.Cursor

/-- Space and timed law at every writer-tick boundary, including the
private ticks. The table being computed within a tick is outside this bound. -/
def Spool.Resumable [DecidableEq V] {G : SimpleGraph V} (S : Socket G I)
    (c : V → ℕ) (h : Public R g n β α) (a : Fetch V I) :=
  let d := 2*(driver R g n).depth
  Fintype.card (Suspended V I R g n) ≤ 2^suspendedBits R n ∧
    ∀ {D : SimpleGraph V} {f : Fetch V I} {j : ℕ} (u : Cursor G a n d j D f)
      (s : State V I j) (i : Fin (Script.fuel j+2)) (b : Verifier.Bank V n)
      (o : Fin (Script.fuel d+2)) (x : Scratch R n),
      let m := u.snapshot s i b o x
      restore m.1.1.1 = some (widen u.fits s) ∧ m.1.1.2.val = i.val ∧ m.1.2 = x ∧
        m.2.1 = b ∧ m.2.2.1 = o ∧ m.2.2.2 = u.memory ∧
        recover G a (expand m.2.2.2) = (D,f) ∧ d - expense (expand m.2.2.2) = j ∧
        ∀ (wire : Channel (stock S c (box R n)) a) (t e : ℕ), t ≤ e →
          ((carrierJob S c h wire j f u i b s).code.run t e).law =
            (Paid.stretch (exchange n) ((carrier G c S.feed R g n j).writer D f s)).timeout (e-t)

theorem Ten.Public.resumable [DecidableEq V] {G : SimpleGraph V}
    (h : Public R g n β α) (hn : Fintype.card V = n) (hi : Fintype.card I ≤ 2^size n)
    (S : Socket G I) (c : V → ℕ) (a : Fetch V I) : Resumable S c h a := by
  refine ⟨h.suspended_space hn hi,?_⟩
  intro D f j u s i b o x
  obtain ⟨hs,hi',hx,hb,ho,hu,hr,hd⟩ := u.snapshot_read s i b o x
  exact ⟨hs,hi',hx,hb,ho,hu,hr,hd,fun _ _ _ ht => Job.run_law _ _ _ ht⟩

end PathPrinting.Electrical
