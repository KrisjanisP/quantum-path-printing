module

public import PathPrinting.TimerRunner
public import PathPrinting.TimerWatch
public import PathPrinting.SharedDelivery

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Timer.Chip Paid Bits

abbrev TimedMenu (P : Pricing) (V I : Type) (d : ℕ) :=
  Option (State V I d) → Timetable P d (Tick V (Option (State V I d)))

variable {P : Pricing} {V I : Type} {d n w : ℕ} (c : Design n (w+1))
  (r : TimedMenu P V I d) (m : ℕ)

/-- Between ticks the entire timer is the returned pair of buffers and
live side. `keep` only acts on the result, outside the writer. -/
def scroll : ℕ → Store V I d → Memory n (w+1) → ℕ → Recipe P ((Option Bool × List V) × ℕ)
  | 0, _, _, j => .stop ((some false,[]),j)
  | f+1, x, a, j =>
    (r (restore x)).wired c m a j fun z v i =>
      match z with
      | none => .stop ((none,[]),i)
      | some (.inl b) => .stop ((some b,[]),i)
      | some (.inr (y,s)) =>
        (scroll f (pack s) v i).follow fun o => .stop (Scribe.keep y o.1,o.2)

/-- The proof reference replaces all writes by their affine count. -/
def script (u : ℕ) :
    ℕ → Option (State V I d) → ℕ → ℕ → Recipe P ((Option Bool × List V) × ℕ)
  | 0, _, _, j => .stop ((some false,[]),j)
  | f+1, x, t, j =>
    ((r x).logged t m).follow fun z =>
      let i := j+u*z.2.2
      match z.1 with
      | none => .stop ((none,[]),i)
      | some (.inl b) => .stop ((some b,[]),i)
      | some (.inr (y,s)) =>
        (script u f s z.2.1 i).follow fun o => .stop (Scribe.keep y o.1,o.2)

variable {m : ℕ}

theorem scroll_eq (hd : d ≤ n) (hm : m < 2^w) (f : ℕ) (x : Store V I d) (a : Memory n (w+1))
    (j t : ℕ) (ht : t ≤ m) (ha : Timer.Chip.Holds a t m 0 (fun _ => (0,false))) :
    scroll c r m f x a j = script r m (rate n (w+1)) f (restore x) t j := by
  induction f generalizing x a j t with
  | zero => rfl
  | succ f ih =>
    rw [scroll,script,Timetable.logged,Timetable.eval_follow]
    conv_lhs =>
      arg 5
      rw [← show j+rate n (w+1)*0 = j by simp]
    apply Timetable.wired_eq c _ hm ha ht le_rfl (by omega)
    intro z t' l v ht' hv
    rcases z with _ | (b|⟨y,s⟩)
    · rfl
    · rfl
    · simp only [Recipe.follow,ih _ _ _ _ ht' hv,restore_pack]

def billed (j u : ℕ) (z : ((Option Bool × List V) × ℕ × ℕ × ℕ) × ℕ) :=
  (((z.1.1,j+u*z.1.2.1),z.1.2.2),z.2)

theorem script_law (D : Observer P) (m u f : ℕ) (x : Option (State V I d)) (t j : ℕ) :
    D.watch (script r m u f x t j) =
      (Scribe.absolute D r m f x t).map (billed j u) := by
  induction f generalizing x t j with
  | zero => simp [script,Observer.watch,Scribe.absolute,ret,PMF.pure_map,billed]
  | succ f ih =>
    rw [script,D.watch_follow,Scribe.absolute,PMF.map_bind]
    congr 1
    funext z
    rcases z with ⟨⟨⟨_|(b|⟨y,s⟩),v,l⟩,p⟩,e⟩
    · simp [Observer.watch,ret,PMF.pure_map,Observer.add,billed]
    · simp [Observer.watch,ret,PMF.pure_map,Observer.add,billed]
    · dsimp only
      rw [D.watch_send,ih,PMF.map_comp,PMF.map_comp,PMF.map_comp]
      congr 1
      funext z
      simp only [Function.comp_apply,billed,Observer.add,Nat.mul_add,Nat.add_assoc]

/-- Boot once, including for a printer which halts without spending
anything. The observation counts the actual loaded and executed writes. -/
def wiredLog (D : Observer P) (m : ℕ) (a : Memory n (w+1)) :=
  let l := Timer.Chip.start n w m
  D.watch (scroll c r m (Script.fuel d+1) none (l.fire a) (l.cost a))

theorem wiredLog_eq (D : Observer P) (hd : d ≤ n) (hm : m < 2^w) (a : Memory n (w+1)) :
    wiredLog c r D m a =
      (replay D r (reset d m)).map (billed (lineSize n (w+1)) (rate n (w+1))) := by
  rw [wiredLog,scroll_eq c r hd hm _ _ _ _ _ (Nat.zero_le m) (start_holds hm a),
    script_law,start_cost,replay_eq]
  rfl

end PathPrinting.Electrical.Spool
