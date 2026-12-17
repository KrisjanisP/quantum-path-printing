module

public import PathPrinting.BitSerial

@[expose] public section
namespace PathPrinting.Bits

variable {d w W : ℕ}

def lane (h : w ≤ W) (p : Pos d w) : Pos d W :=
  (p.1, Fin.castLE h p.2)

def view (h : w ≤ W) (m : Duo d W) : Duo d w :=
  fun b p => m b (lane h p)

def Tap.wide (a : Tap d w) (h : w ≤ W) : Tap d W :=
  match a with
  | .const b => .const b
  | .read p => .read (lane h p)

def Cell.wide (c : Cell d w) (h : w ≤ W) : Cell d W :=
  ⟨c.a.wide h, c.b.wide h, c.c.wide h, c.f⟩

def Write.wide (i : Write d w) (h : w ≤ W) : Write d W :=
  ⟨i.src, lane h i.dst, i.c.wide h⟩

def Code.wide (p : Code d w) (h : w ≤ W) : Code d W :=
  p.map (fun i => i.wide h)

theorem lane_injective (h : w ≤ W) : Function.Injective (lane (d := d) h) := by
  intro ⟨a, b⟩ ⟨c, e⟩ he
  have ha : a = c := congrArg Prod.fst he
  have hb : b = e := Fin.ext (congrArg (fun x : Pos d W => x.2.val) he)
  cases ha
  cases hb
  rfl

theorem Tap.wide_eval (a : Tap d w) (h : w ≤ W) (m : Buffer d W) :
    (a.wide h).eval m = a.eval (fun p => m (lane h p)) := by
  cases a <;> rfl

theorem Cell.wide_eval (c : Cell d w) (h : w ≤ W) (m : Buffer d W) :
    (c.wide h).eval m = c.eval (fun p => m (lane h p)) := by
  simp [Cell.wide, Cell.eval, Tap.wide_eval]

theorem Write.wide_eval (i : Write d w) (h : w ≤ W) (m : Duo d W) :
    view h ((i.wide h).eval m) = i.eval (view h m) := by
  funext b p
  simp [view, Write.eval, Write.wide, Cell.wide_eval, (lane_injective h).eq_iff]
  rfl

theorem Code.wide_length (p : Code d w) (h : w ≤ W) :
    (p.wide h).length = p.length := by
  simp [Code.wide]

theorem Code.wide_run (p : Code d w) (h : w ≤ W) (m : Duo d W) :
    view h ((p.wide h).run m) = p.run (view h m) := by
  induction p generalizing m with
  | nil => rfl
  | cons i p ih =>
    change view h (Code.run (Code.wide p h) ((i.wide h).eval m)) =
      Code.run p (i.eval (view h m))
    rw [ih, Write.wide_eval]

theorem Code.wide_outside (p : Code d w) (h : w ≤ W) (m : Duo d W)
    (b : Bool) (x : Pos d W) (hx : ∀ y : Pos d w, lane h y ≠ x) :
    (p.wide h).run m b x = m b x := by
  induction p generalizing m with
  | nil => rfl
  | cons i p ih =>
    change Code.run (Code.wide p h) ((i.wide h).eval m) b x = m b x
    rw [ih]
    simp [Write.eval, Write.wide, Ne.symm (hx i.dst)]

end PathPrinting.Bits
