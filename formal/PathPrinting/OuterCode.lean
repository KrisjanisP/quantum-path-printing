module

public import PathPrinting.OuterStack

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer

variable {V E : Type} {M : E → Type}

abbrev Item (V E : Type) (d : ℕ) :=
  (Fin (d+1) × V × V) ⊕ (E × V × V × V × V)

abbrev Row (V E : Type) (d : ℕ) := Fin (2*d+1) → Option (Item V E d)

private def decodeItem {d : ℕ} : Item V E d → Frame V E
  | .inl (k,x,y) => .call k.val x y
  | .inr (e,x,y,a,b) => .submit e x y a b

/-- Store the occupied stack entries at their original indices. -/
def encodeStack (d : ℕ) : {st : List (Frame V E) // FitsStack d st} → Row V E d :=
  fun st i => (st.val[i.val]?).pmap (p := fun f => f ∈ st.val)
    (fun
      | .call k x y, hm => .inl (⟨k,Nat.lt_succ_of_le (st.property.call_le hm)⟩,x,y)
      | .submit e x y a b, _ => .inr (e,x,y,a,b))
    (fun _ hm => List.mem_of_getElem? hm)

private theorem read_encodeStack {d : ℕ} (st : {st : List (Frame V E) // FitsStack d st})
    (i : Fin (2*d+1)) :
    (encodeStack d st i).map decodeItem = st.val[i.val]? := by
  rw [encodeStack, Option.map_pmap]
  trans (st.val[i.val]?).pmap (p := fun f => f ∈ st.val) (fun f _ => f)
    (fun _ hm => List.mem_of_getElem? hm)
  · apply Option.pmap_congr (fun _ => Iff.rfl) _ rfl
    intro f hf
    cases f <;> rfl
  · rw [Option.pmap_eq_map]
    exact congrFun Option.map_id _

theorem encodeStack_injective (d : ℕ) :
    Function.Injective (encodeStack (V := V) (E := E) d) := by
  intro s t h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2*d+1
  · have he := congrFun h (⟨i,hi⟩ : Fin (2*d+1))
    simpa only [read_encodeStack] using congrArg (Option.map decodeItem) he
  · have hm := Nat.le_of_not_gt hi
    rw [List.getElem?_eq_none (s.property.size.trans hm),
      List.getElem?_eq_none (t.property.size.trans hm)]

abbrev Code (c : Engine V E M) (d : ℕ) (R : ∀ e, M e → Prop) :=
  (Fin (d+1) × V × V) ⊕ Row V E d ×
    Option (V × V × V × V × (Σ e, Fin (c.limit e+1) × {z : M e // R e z}))

/-- The saved state is either a start command or a stack with at most one active run. -/
def encodeWork (c : Engine V E M) (d : ℕ) (R : ∀ e, M e → Prop) :
    {t : Work V E M // Small c d R t} → Code c d R
  | ⟨.start k x y,h⟩ => .inl (⟨k,Nat.lt_succ_of_le h⟩,x,y)
  | ⟨.loop st,h⟩ => .inr (encodeStack d ⟨st,h⟩,none)
  | ⟨.run st e x y a b m z,h⟩ =>
    .inr (encodeStack d ⟨st,h.1⟩,some (x,y,a,b,⟨e,⟨m,Nat.lt_succ_of_le h.2.1⟩,⟨z,h.2.2⟩⟩))

theorem encodeWork_injective (c : Engine V E M) (d : ℕ) (R : ∀ e, M e → Prop) :
    Function.Injective (encodeWork c d R) := by
  intro ⟨t,ht⟩ ⟨u,hu⟩ h
  apply Subtype.ext
  cases t <;> cases u <;> simp [encodeWork] at h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    rfl
  · have hst := congrArg Subtype.val (encodeStack_injective d h)
    cases hst
    rfl
  · obtain ⟨hs,rfl,rfl,rfl,rfl,hz⟩ := h
    have hst := congrArg Subtype.val (encodeStack_injective d hs)
    dsimp only at hst
    cases hst
    have he := hz.1
    cases he
    have hp := eq_of_heq hz.2
    obtain ⟨hm,hz'⟩ := Prod.mk.inj hp
    have hm' := congrArg Fin.val hm
    have hv := congrArg Subtype.val hz'
    dsimp only at hm' hv
    cases hm'
    cases hv
    rfl

end PathPrinting.Blocks.Outer
