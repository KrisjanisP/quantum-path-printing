module

public import PathPrinting.ArborRowCursor

@[expose] public section
namespace PathPrinting.Bits

variable {d w : ℕ}

/-- Execute one optional write at each consecutive index, starting at zero. -/
def execute (f : ℕ → Option (Write d w)) (k : ℕ) (m : Duo d w) : Duo d w :=
  go k 0 m
where
  go : ℕ → ℕ → Duo d w → Duo d w
    | 0, _, m => m
    | k + 1, i, m =>
      let next := match f i with
        | some a => a.eval m
        | none => m
      go k (i + 1) next

private theorem execute_go_eq (p : Code d w) (f : ℕ → Option (Write d w)) (i : ℕ)
    (h : ∀ j, f (i + j) = p[j]?) (m : Duo d w) :
    execute.go f p.length i m = p.run m := by
  induction p generalizing i m with
  | nil => rfl
  | cons a p ih =>
    have hhead : f i = some a := by simpa only [Nat.add_zero, List.getElem?_cons_zero] using h 0
    have htail (j : ℕ) : f (i + 1 + j) = p[j]? := by
      rw [show i + 1 + j = i + (j + 1) by omega, h, List.getElem?_cons_succ]
    change execute.go f (p.length + 1) i m = Code.run p (a.eval m)
    simp only [execute.go, hhead]
    exact ih (i + 1) htail (a.eval m)

theorem execute_eq {p : Code d w} {f : ℕ → Option (Write d w)}
    (h : ∀ i, f i = p[i]?) (m : Duo d w) :
    execute f p.length m = p.run m :=
  execute_go_eq p f 0 (fun j => by simpa only [Nat.zero_add] using h j) m

namespace Schedule

/-- Fire the padded schedule one write at a time without constructing its code. -/
def fire (p : Schedule w) (t : ℕ) (a : Deck 6 w) : Deck 6 w :=
  (parity a.1 t, execute (p.dispatch t a.1) (t * 6 * w) a.2)

theorem fire_eq (p : Schedule w) {t : ℕ} (ht : p.len ≤ t) (a : Deck 6 w) :
    p.fire t a = (p.block t).fire a := by
  rw [fire, Block.fire, p.block_out ht, ← p.block_len ht a.1, execute_eq (p.dispatch_eq ht a.1)]

end Schedule
end PathPrinting.Bits
