module

public import PathPrinting.BallServiceCode
public import PathPrinting.BallWriterCode

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c}

/-- Choose the untimed body once. A deadline specializes it by pruning
unaffordable requests before any of their outcomes can be drawn. -/
structure Body (P : Settings) (G : SimpleGraph V) (B : Bank V c)
    (R : Routes V U c w) (O : U → Word w) (r b A : ℕ) (α : ℝ) where
  code : Stream.Stack V → Recipe (P.allowed G R O r) (Tick V (Stream.Stack V))
  law : ∀ z, (code z).law = P.slotWriter B r G b A α z

namespace Settings

theorem body (P : Settings) (G : SimpleGraph V) (h : Routes.Supplies R O B)
    (r b A : ℕ) (α : ℝ) : Nonempty (Body P G B R O r b A α) := by
  have he := Builds.streamStep (P.askSlots_builds G r h b A α) (P.heightCap (Fintype.card V))
  unfold Builds at he
  choose code hc using he
  exact ⟨⟨code,hc⟩⟩

end Settings

namespace Body
variable {P : Settings} {G : SimpleGraph V} {r b A : ℕ} {α : ℝ}
  (T : Body P G B R O r b A α)

def timed : Scribe.Timed (P.allowed G R O r) V (Stream.Stack V) :=
  fun z m => (T.code z).trim m

theorem fits (z : Stream.Stack V) (m : ℕ) : (T.timed z m).Within m :=
  Recipe.trim_within _ _

theorem timed_law (z : Stream.Stack V) (m : ℕ) :
    (T.timed z m).law = (P.slotWriter B r G b A α z).timeout m := by
  rw [timed, Recipe.trim_law,T.law]

theorem execute_eq (k : ℕ) (z : Stream.Stack V) (m : ℕ) :
    Scribe.execute T.timed k z m = (P.slotWriter B r G b A α).limited k z m :=
  Scribe.execute_eq T.timed_law _ _ _

end Body
end PathPrinting.Balls
