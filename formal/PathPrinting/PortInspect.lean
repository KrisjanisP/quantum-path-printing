module

public import PathPrinting.EndRead

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped GraphFlow
variable {V A J D : Type} {G F : SimpleGraph V} {p q r l d : ℕ}

def packet (enc : V × Loc p q ↪ Word d) (x y : Word d) :
    Option ((V × Fin (2^p)) × (V × Fin (2^p))) := by
  classical
  exact if x = y then none else
    match Adapter.parse enc x, Adapter.parse enc y with
    | some (u,.inl i), some (v,.inl j) => some ((u,i),(v,j))
    | _,_ => none

def Ports.legTag (P : Ports G p) (L : Slots.Layout V J F.edgeSet D)
    (i : Idx J F.edgeSet D) : Option ((V × Fin (2^p)) × (V × Fin (2^p))) :=
  match i with
  | .inr (.inl z) =>
    let (x,y) := ends L.G z
    some ((x,P.atPort x y),(y,P.atPort y x))
  | _ => none

namespace Adapter
variable (B : Adapter V A p r l) (O : A → Word r)
  (enc : V × Loc p q ↪ Word d) (fallback : V) (retain : V → V → Bool)

def inspectPorts (x : Word d) : Option ((V × Fin (2^p)) × (V × Fin (2^p))) :=
  let t := (B.batch enc fallback retain true).run O (ready d r l (x,zero d))
  packet enc x t.1.2

variable {B O retain} {P : Ports G p} {L : Slots.Layout V J F.edgeSet D}
  {e : Wiring L p q} (h : B.Supplies O P) (hk : Keeps G F retain)

include h hk in
theorem Supplies.inspectOffset {offset : J → Fin (2^(p+q))}
    (hf : P.OffsetFits e offset) (hg : F ≤ G)
    (ho : GraphFlow.IsOrientation F L.G) (i : Idx J F.edgeSet D) :
    B.inspectPorts O enc fallback retain (e.address enc i) = P.legTag L i := by
  classical
  rw [Adapter.inspectPorts,h.query enc fallback hk]
  change packet enc (e.address enc i)
    (xorWord (zero d) (P.reciprocal F enc (e.address enc i))) = _
  rw [xor_empty]
  have hr : P.reciprocal F enc (e.address enc i) =
      e.address enc (mate J F.edgeSet D i) :=
    (enc.injective.extend_apply (enc ∘ P.route F q) id (e.index i)).trans
      (congrArg enc (hf.route hg ho i))
  rw [hr]
  rcases i with a | ⟨f,b⟩ | j
  · simp [packet,mate,Ports.legTag]
  · have hn : e.address enc (.inr (.inl (f,b))) ≠ e.address enc (.inr (.inl (f,!b))) := by
      intro he
      have := (e.address enc).injective he
      cases b <;> simp at this
    change packet enc _ (e.address enc (.inr (.inl (f,!b)))) = _
    rw [packet,ite_eq_right hn]
    simp only [Wiring.address,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      parse,enc.injective.extend_apply]
    rw [hf.leg,hf.leg]
    cases b <;> rfl
  · simp [packet,mate,Ports.legTag]

include h hk in
theorem Supplies.inspectPorts (hf : P.Fits e) (hg : F ≤ G)
    (ho : GraphFlow.IsOrientation F L.G) (i : Idx J F.edgeSet D) :
    B.inspectPorts O enc fallback retain (e.address enc i) = P.legTag L i :=
  h.inspectOffset enc fallback hk hf.zero_offset hg ho i

end Adapter
end PathPrinting.Physical
