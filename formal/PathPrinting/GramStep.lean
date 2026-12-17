module

public import PathPrinting.GramPanel

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Panel.Valid
variable {I X E A : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : ℕ} {o : X → I → A} {v : Place I X T → E}
    (h : Valid o v)

include h in
/-- One isometry per answer, chosen even for answers which never occur. -/
theorem local_action (a : A) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ t x i, o x i = a → U (v (false,t,x,i)) = v (true,t,x,i) := by
  let Z := {z : Fin (T+1) × X × I // o z.2.1 z.2.2 = a}
  obtain ⟨U,hU⟩ := gram_move (fun z : Z => v (false,z.val)) (fun z => v (true,z.val))
    (fun z z' => h.answer _ _ _ _ _ _ (z.property.trans z'.property.symm))
  exact ⟨U,fun t x i hi => hU ⟨(t,x,i),hi⟩⟩

include h in
theorem move (t : Fin T) :
    ∃ U : Bank I E →ₗᵢ[ℂ] Bank I E, ∀ x,
      U (WithLp.toLp 2 fun i => v (true,t.castSucc,x,i)) =
        WithLp.toLp 2 (fun i => v (false,t.succ,x,i)) := by
  apply gram_move
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact h.next t x y

def oracle (a : A) : E →ₗᵢ[ℂ] E := Classical.choose (h.local_action a)

def gate (t : ℕ) : Bank I E →ₗᵢ[ℂ] Bank I E :=
  if ht : t < T then Classical.choose (h.move ⟨t,ht⟩) else LinearIsometry.id

theorem realizes (t : Fin T) (x : X) :
    h.gate t.val (WithLp.toLp 2 fun i => h.oracle (o x i) (v (false,t.castSucc,x,i))) =
      WithLp.toLp 2 (fun i => v (false,t.succ,x,i)) := by
  have ho (i : I) : h.oracle (o x i) (v (false,t.castSucc,x,i)) = v (true,t.castSucc,x,i) :=
    Classical.choose_spec (h.local_action (o x i)) t.castSucc x i rfl
  simp only [ho,gate,dite_eq_left t.isLt]
  exact Classical.choose_spec (h.move t) x

end PathPrinting.Deferred.Panel.Valid
