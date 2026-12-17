module

public import PathPrinting.ArborRowRound
public import PathPrinting.ArborDigits

@[expose] public section
namespace PathPrinting.Bits.Flat

variable {b : ℕ}

def phaseWrites (b i : ℕ) := 6*width b + (i+2)*(roundDepth b*6*width b)

/-- Proof observer only. The driver needs just the new live slot and
the countdown. It never keeps this list of slices or a cost log. -/
def observeFrom (s : ClockIn b) :
    ℕ → Store (width b) → List (ℕ × Slice b) → ℕ →
      Store (width b) × List (ℕ × Slice b) × ℕ
  | 0, v, rev, c => (v,rev.reverse,c)
  | i+1, v, rev, c =>
    let a := phase s i v
    observeFrom s i a (immediate.block s (i,output b a) :: rev) (c+phaseWrites b i)

def observe (s : ClockIn b) (k : ℕ) (v : Store (width b)) := observeFrom s k v [] 0

theorem observeFrom_eq (s : ClockIn b) (k : ℕ) (v : Store (width b))
    (rev : List (ℕ × Slice b)) (c : ℕ) :
    Prod.map liveDeck id (observeFrom s k v rev c) =
      (immediate.indexed b).observeFrom s k (liveDeck v) rev c := by
  induction k generalizing v rev c with
  | zero => rfl
  | succ i ih =>
    rw [observeFrom,ih,immediate.Engine.observeFrom,immediate.Engine.stageBilled_cost,
      immediate.Engine.stageBilled_deck,output,phase_eq]
    rfl

theorem observe_eq (s : ClockIn b) (k : ℕ) (v : Store (width b)) :
    Prod.map liveDeck id (observe s k v) =
      (immediate.indexed b).observe s k (liveDeck v) :=
  observeFrom_eq s k v [] 0

end PathPrinting.Bits.Flat

namespace PathPrinting.Forest.Arbor.Line

variable {n a : ℕ} {X : Type} (L : Line n a X)

theorem indexed_trace (ha : a+22 ≤ digits n) (h : L.Ready)
    (v : Bits.Flat.Store (Bits.width L.width)) :
    let z := Bits.Flat.observe (L.input h) L.stages v
    z.2.1 = Bits.immediate.blocks (L.engine h).phases ∧
      z.2.2 ≤ pencil (digits n)*(L.stages*(L.stages+1)) := by
  have hr := congrArg Prod.snd (Bits.Flat.observe_eq (L.input h) L.stages v)
  change (Bits.Flat.observe (L.input h) L.stages v).2 = _ at hr
  dsimp only
  rw [hr]
  exact ((Order.arithmetic ha Bits.immediate.indexed (.walk L)) h).2 (Bits.Flat.liveDeck v)

end PathPrinting.Forest.Arbor.Line
