module

public import PathPrinting.WireTrace

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} [Fintype V] {H G : SimpleGraph V} {K : Set V} {s t : V} {w : ℕ}
attribute [local instance] Classical.propDecidable

/-- Choose either orientation once per wire. Its two mouths have
different first vertices; neither mouth can serve a different wire. -/
theorem wire_mouths (hk : ∀ v, v ∉ K → H.degree v ≤ 2) :
    (wires H K).ncard * 2 ≤ (mouths H K).ncard := by
  have f (F : wires H K) :
      ∃ (x y : V) (p : H.Walk x y), Segment K p ∧ traceOf p = F.val := F.property
  choose x y p hp using f
  let g : wires H K × Bool → mouths H K := fun ⟨F,b⟩ =>
    if b then ⟨_,(hp F).1.mouth⟩ else ⟨_,(hp F).1.reverse.mouth⟩
  have spec (F : wires H K) (b : Bool) :
      ∃ (u v : V) (q : H.Walk u v), Segment K q ∧ (u,q.snd) = (g (F,b)).val ∧
        traceOf q = F.val := by
    cases b
    · exact ⟨_,_,_,(hp F).1.reverse,rfl,by rw [trace_reverse,(hp F).2]⟩
    · exact ⟨_,_,_,(hp F).1,rfl,(hp F).2⟩
  have inj : Function.Injective g := by
    rintro ⟨F,b⟩ ⟨J,c⟩ he
    obtain ⟨_,_,_,hl,hL,hl'⟩ := spec F b
    obtain ⟨_,_,_,hr,hR,hr'⟩ := spec J c
    have eq : F = J := Subtype.ext (hl'.symm.trans
      ((hl.same_mouth hk hr (by rw [hL,hR,he])).trans hr'))
    subst J
    have hu := congrArg (fun m : mouths H K => m.val.1) he
    cases b <;> cases c
    · rfl
    · exact ((hp F).1.2.1 hu.symm).elim
    · exact ((hp F).1.2.1 hu).elim
    · rfl
  have bound := Nat.card_le_card_of_injective g inj
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at bound
  exact bound

noncomputable def cabling (G : SimpleGraph V) (s t : V) :=
  wires (core G s t) (kept (core G s t) s t)

theorem wire_count (hne : s ≠ t) (hst : G.Reachable s t)
    (hw : RankLE (core G s t) {v | OnRoute G s t v} w) :
    (cabling G s t).ncard ≤ 3*w+1 := by
  unfold cabling
  have := (wire_mouths (unkept (core G s t) s t)).trans (mouth_count hne hst hw)
  omega

end PathPrinting.Blocks
