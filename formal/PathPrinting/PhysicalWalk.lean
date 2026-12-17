module

public import PathPrinting.AddressMap
public import PathPrinting.CleanTransfer
public import PathPrinting.ReversePort
public import PathPrinting.AddressBus

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped GraphFlow

variable {V A E D : Type} {p q d u : ℕ} {L : Slots.Layout V A E D}

def Wiring.address (e : Wiring L p q) (enc : V × Loc p q ↪ Word d) :=
  e.index.toEmbedding.trans enc

theorem Wiring.recode (e : Wiring L p q) (enc : V × Loc p q ↪ Word d)
    (x : Idx A E D → ℝ) :
    Ripple.inject (clean (e.address enc)) x =
      padVector (clean enc) (x ∘ e.index.symm) := by
  have hr : Ripple.inject e.index.toEmbedding x = x ∘ e.index.symm := by
    funext j
    obtain ⟨i,rfl⟩ := e.index.surjective j
    exact (Ripple.inject_apply e.index.toEmbedding x i).trans
      (congrArg x (e.index.symm_apply_apply i).symm)
  rw [← hr]
  exact (Ripple.inject_trans e.index.toEmbedding (clean enc) x).symm

section
variable [Fintype V] [Fintype A] [Fintype E] [Fintype D]

theorem Wiring.turn_eq (e : Wiring L p q) (enc : V × Loc p q ↪ Word d)
    (T : Set V) (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) {α : ℝ} (ha : α ≠ 0)
    (f : Word d → Word d) (pin : Word d → Bool)
    (hf : ∀ i, f (e.address enc i) = e.address enc (mate A E D i))
    (hp : ∀ i, pin (e.address enc i) = pinBit i) (x : Space A E D) :
    turn enc T f pin (place (clean (e.address enc)) x) =
      place (clean (e.address enc)) (Reflection.walkCLM (edgeProjector A E D)
        (L.vertexProjector (2^q) α T) x) := by
  rw [Reflection.walkCLM_apply]
  apply congrArg (WithLp.toLp 2)
  change signed f pin (padMap (clean enc) (vertexMap p q T)
    (Ripple.inject (clean (e.address enc)) x.ofLp)) = _
  rw [e.recode,padMap_vector,e.vertex_map T hv ha,← e.recode]
  exact signed_eq (e.address enc) f pin hf hp _

end

variable {G F : SimpleGraph V} {M : Slots.Layout V A F.edgeSet D}
  {P : Ports G p} {e : Wiring M p q}

def Ports.reciprocal (P : Ports G p) (F : SimpleGraph V) (enc : V × Loc p q ↪ Word d) :=
  Function.extend enc (enc ∘ P.route F q) id

def pinTest (pin : A → V) (enc : V × Loc p q ↪ Word d) :=
  Function.extend enc (isPin pin) (fun _ => false)

def Ports.walk (P : Ports G p) (F : SimpleGraph V) (T : Set V) (pin : A → V)
    (enc : V × Loc p q ↪ Word d) :=
  turn enc T (P.reciprocal F enc) (pinTest pin enc)

/-- The exchange is driven by the original port oracle and the filtered
edge test, with the old address cleared. The mask is independent of the
edge test. The equality is on the entire two-word amplitude array. -/
theorem Ports.Fits.walk_eq [Fintype V] [Fintype A] [Fintype D]
    (h : P.Fits e) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F M.G)
    (T : Set V) (hv : M.Valid (fun _ => (2:ℝ)^p) (2^q)) {α : ℝ} (ha : α ≠ 0)
    (enc : V × Loc p q ↪ Word d) (x : Space A F.edgeSet D) :
    P.walk F T M.pin enc (place (clean (e.address enc)) x) =
      place (clean (e.address enc)) (Reflection.walkCLM (edgeProjector A F.edgeSet D)
        (M.vertexProjector (2^q) α T) x) := by
  apply e.turn_eq enc T hv ha
  · intro i
    exact (enc.injective.extend_apply (enc ∘ P.route F q) id (e.index i)).trans
      (congrArg enc (h.route hg ho i))
  · intro i
    exact (enc.injective.extend_apply (isPin M.pin) (fun _ => false) (e.index i)).trans
      (h.mark i)

end PathPrinting.Physical
