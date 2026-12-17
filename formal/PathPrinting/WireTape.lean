module

public import PathPrinting.WireCost
public import PathPrinting.BitReuse

@[expose] public section
noncomputable section
namespace PathPrinting.Bits
open Comparison
variable {b k W : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Selecting the two possible borrow gates only needs the corresponding
bit in word one of the source buffer. No new integer register is needed. -/
theorem borrow_tap (h : width b ≤ W) (m : Duo 7 W) (src : Bool) (i : Fin b) :
    Ripple.borrow (wordAt (view h m src) 1).toNat i.val =
      fun x c => if m src (1,Fin.castLE (show b ≤ W by unfold width at h; omega) i)
        then (!x || c) else (!x && c) := by
  let j : Fin (width b) := ⟨i.val,by unfold width; omega⟩
  funext x c
  rw [Ripple.borrow,BitVec.testBit_toNat,wordAt_bit _ _ j]
  rfl

/-- Each classical tape slice runs once. Its new numerator controls the
two comparator scans. Only one enable is needed even deep in the tail. -/
def Chain.wired (h : width b ≤ W) (U : H →L[ℝ] H) :
    {k : ℕ} → Chain b k → Duo 7 W →
      Duo 7 W × Ripple.Bill × (Ripple.Bank b k H → Ripple.Bank b k H)
  | _, .nil, m => (m, Ripple.total b 0 0, id)
  | i+1, .next q p, m =>
    let m' := (q.code.wide h).run m
    let a := (wordAt (view h m' q.out) 1).toNat
    let g := Ripple.stage b a i
    let t := p.wired h U m'
    (t.1, g.bill (q.code.wide h).length t.2.1,
      fun x => Ripple.leave (fun e l => t.2.2 (g.enter U x e l)))

def Driver.wired (d : Driver b k) (h : width b ≤ W) (U : H →L[ℝ] H) (m : Duo 7 W) :=
  let t := d.phases.wired h U ((d.load.wide h).run m)
  (t.1, t.2.1.load (d.load.wide h).length, t.2.2)

theorem Chain.wired_cost (p : Chain b k) (h : width b ≤ W) (U : H →L[ℝ] H)
    (m : Duo 7 W) :
    (p.wired h U m).1 = (p.writes h).run m ∧
      (p.wired h U m).2.1 = Ripple.total b k p.cost := by
  induction p generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | next q p ih =>
    obtain ⟨ht,hc⟩ := ih ((q.code.wide h).run m)
    simp only [wired,writes,cost,ht,hc,Code.wide_length,Ripple.stage_bill]
    simp only [Code.run,List.foldl_append,and_self]

theorem Driver.wired_cost (d : Driver b k) (h : width b ≤ W) (U : H →L[ℝ] H)
    (m : Duo 7 W) :
    (d.wired h U m).1 = (d.writes h).run m ∧
      (d.wired h U m).2.1 = Ripple.total b k d.cost := by
  obtain ⟨ht,hc⟩ := d.phases.wired_cost h U ((d.load.wide h).run m)
  simp only [wired,writes,cost,ht,hc,Code.wide_length,Ripple.total,Ripple.Bill.load]
  simp only [Code.run,List.foldl_append,and_self]

theorem Chain.Valid.wired_eq {p : Chain b k} {src : Bool} (hp : p.Valid src)
    (s : ClockIn b) (h : width b ≤ W) (U : H →L[ℝ] H)
    (m : Duo 7 W) (hm : Loaded s src (view h m)) (x : Bool → Wave b k H) :
    (p.wired h U m).2.2 (Ripple.pack x) =
      Ripple.pack (Ripple.enabled (p.evolve U (view h m)) x) := by
  induction p generalizing src m with
  | nil =>
    change Ripple.pack x = Ripple.pack (Ripple.enabled LinearMap.id x)
    congr 1
    funext e
    simp [Ripple.enabled]
  | @next i q p ih =>
    let m' := (q.code.wide h).run m
    obtain ⟨hl,ha⟩ := hp.1.2 s (view h m) hm
    have hv : view h m' = q.code.run (view h m) := q.code.wide_run h m
    have hlt : (wordAt (view h m' q.out) 1).toNat < 2^b := by
      rw [hv,ha]
      exact integerThreshold_lt _ _ _
    have hi := ih hp.2 m' (by rw [hv]; exact hl)
    unfold m' at hlt hi hv
    simp only [Chain.wired,Ripple.enter_eq hlt,hi]
    rw [Ripple.leave_eq,Chain.evolve,hv]

theorem Driver.Valid.wired_eq {s : ClockIn b} {d : Driver b k} (hd : d.Valid s)
    (h : width b ≤ W) (U : H →L[ℝ] H) (m : Duo 7 W) (x : Bool → Wave b k H) :
    (d.wired h U m).2.2 (Ripple.pack x) =
      Ripple.pack (Ripple.enabled (d.tape h U m).2 x) := by
  rw [Driver.tape_eq]
  have hl := hd.2.1 (view h m)
  have he := hd.2.2.wired_eq s h U ((d.load.wide h).run m)
    (by rw [Code.wide_run]; exact hl) x
  rw [Code.wide_run] at he
  exact he

end PathPrinting.Bits
