module

public import PathPrinting.AccessSwap
public import PathPrinting.EdgeLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped GraphFlow
variable {V A J D : Type} {G F : SimpleGraph V} {p q r l d : ℕ}

def endpoints (enc : V × Loc p q ↪ Word d) (x y : Word d) : Option (Sym2 V) := by
  classical
  exact if x = y then none else do
    let a ← Adapter.parse enc x
    let b ← Adapter.parse enc y
    return s(a.1,b.1)

namespace Adapter
variable (B : Adapter V A p r l) (O : A → Word r)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (retain : V → V → Bool)

/-- After measurement one more batch recovers the other endpoint.
Only the old and returned words are needed, not any numbering of spares. -/
def inspect (x : Word d) : Option (Sym2 V) :=
  let t := (B.batch enc fallback retain true).run O (ready d r l (x,zero d))
  endpoints enc x t.1.2

variable {B O retain} {P : Ports G p} {L : Slots.Layout V J F.edgeSet D}
  {e : Wiring L p q} (h : B.Supplies O P) (hk : Keeps G F retain)

include h hk in
theorem Supplies.inspect_word (x : Word d) :
    B.inspect O enc fallback retain x = endpoints enc x (P.reciprocal F enc x) := by
  rw [inspect,h.query enc fallback hk]
  change endpoints enc x (xorWord (zero d) (P.reciprocal F enc x)) = _
  rw [xor_empty]

include h hk in
theorem Supplies.inspect (hf : P.Fits e) (hg : F ≤ G) (ho : GraphFlow.IsOrientation F L.G)
    (i : Idx J F.edgeSet D) :
    B.inspect O enc fallback retain (e.address enc i) =
      (edgeTag J F.edgeSet D i).map Subtype.val := by
  classical
  rw [h.inspect_word enc fallback hk]
  have hr : P.reciprocal F enc (e.address enc i) =
      e.address enc (mate J F.edgeSet D i) :=
    (enc.injective.extend_apply (enc ∘ P.route F q) id (e.index i)).trans
      (congrArg enc (hf.route hg ho i))
  rw [hr]
  rcases i with a | ⟨f,b⟩ | j
  · simp [endpoints,mate,edgeTag]
  · have hn : e.address enc (.inr (.inl (f,b))) ≠ e.address enc (.inr (.inl (f,!b))) := by
      intro he
      have := (e.address enc).injective he
      cases b <;> simp at this
    change endpoints enc _ (e.address enc (.inr (.inl (f,!b)))) = some f.val
    rw [endpoints,ite_eq_right hn]
    simp only [Wiring.address,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      parse,enc.injective.extend_apply,Option.pure_def]
    rw [hf.leg,hf.leg]
    exact congrArg some (ends_eq L.G ho (f,b))
  · simp [endpoints,mate,edgeTag]

end Adapter
end PathPrinting.Physical
