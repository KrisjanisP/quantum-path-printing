module

public import PathPrinting.OracleMove
public import PathPrinting.OracleAdapter

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {V A : Type} {G F : SimpleGraph V} {p q r l d : ℕ}

def ready (d r l : ℕ) : Pair d ↪ Tape (Word d) r l d :=
  ⟨fun z => (z,clearReplies r l),fun _ _ h => congrArg Prod.fst h⟩

def cross (d r l : ℕ) (on : Bool) : Equiv.Perm (Tape (Word d) r l d) :=
  if on then Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _) else Equiv.refl _

namespace Adapter
variable (B : Adapter V A p r l) (O : A → Word r)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (retain : V → V → Bool)

/-- Inactive sectors suppress only the copy and the swap. Each raw oracle
is used on all sectors, always with an address of type `A`. -/
def move (on : Bool) : Equiv.Perm (Tape (Word d) r l d) :=
  let g := (B.batch enc fallback retain on).run O
  (g.trans (cross d r l on)).trans g

def moveCalls (on : Bool) := 2 * (B.batch enc fallback retain on).calls

theorem moveCalls_eq (on : Bool) :
    B.moveCalls enc fallback retain on = 4*(l+1) := by
  rw [moveCalls,Batch.calls_eq]
  omega

variable {B O retain} {P : Ports G p} (h : B.Supplies O P) (hk : Keeps G F retain)

include h hk in
theorem Supplies.query (on : Bool) (x : Pair d) :
    (B.batch enc fallback retain on).run O (ready d r l x) =
      ready d r l (if on then Physical.query (P.reciprocal F enc) x else x) := by
  rcases x with ⟨x,w⟩
  rw [show ready d r l (x,w) = ((x,w),clearReplies r l) from rfl,
    Batch.clean,h.answer hk]
  cases on
  · simp only [Bool.false_eq_true,↓reduceIte,xor_clear]
    rfl
  · rfl

include h hk in
theorem Supplies.move (on : Bool) (x : Pair d) :
    B.move O enc fallback retain on (ready d r l x) =
      ready d r l ((if on then exchange (P.reciprocal F enc) else Equiv.refl _) x) := by
  unfold Adapter.move
  simp only [Equiv.trans_apply,h.query enc fallback hk]
  cases on
  · change (B.batch enc fallback retain false).run O (ready d r l x) = _
    exact h.query enc fallback hk false x
  · let f := P.reciprocal F enc
    change (B.batch enc fallback retain true).run O
      (ready d r l (Physical.query f x).swap) = _
    exact h.query enc fallback hk true _

include h hk in
theorem Supplies.move_wave (on : Bool) (v : Pair d → ℝ) :
    Ripple.permute (B.move O enc fallback retain on) (Ripple.inject (ready d r l) v) =
      Ripple.inject (ready d r l)
        (Ripple.permute (if on then exchange (P.reciprocal F enc) else Equiv.refl _) v) :=
  Ripple.permute_inject _ _ _ (h.move enc fallback hk on) v

end Adapter
end PathPrinting.Physical
