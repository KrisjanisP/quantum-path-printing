module

public import PathPrinting.NextRow
public import PathPrinting.Fees

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (R D : Answers V r L) (keys : List (ℕ × V))

/-- Proof-side completion of a partial transcript. The new estimates
and direction replies are keyed by entering depth and pin, even when
the graph queried is an earlier checkpoint. -/
def patch : Answers V r L := by
  classical
  exact { R with
    estimate := fun k i K x =>
      if (k,x) ∈ keys then D.estimate k i K x else R.estimate k i K x
    table := fun k i K x =>
      if (k,x) ∈ keys then D.table k i K x else R.table k i K x }

variable [Fintype V] {σ : Q.Seeds} {f : V ↪ Bits r} {c : V → ℕ} {τ : Fin L → Seed r}

theorem Correct.patch {R D : Answers V r L} (h : R.Correct σ f c τ)
    (hd : D.Correct σ f c τ) (keys : List (ℕ × V)) :
    (R.patch D keys).Correct σ f c τ := by
  classical
  refine ⟨h.scan,?_,?_,h.read⟩
  · intro k i hi x hx
    by_cases hk : (k,x) ∈ keys
    · simpa only [Answers.patch,hk,↓reduceIte] using hd.mass k i hi x hx
    · simpa only [Answers.patch,hk,↓reduceIte] using h.mass k i hi x hx
  · intro k i hi x hx u v
    by_cases hk : (k,x) ∈ keys
    · simpa only [Answers.patch,hk,↓reduceIte] using hd.replies k i hi x hx u v
    · simpa only [Answers.patch,hk,↓reduceIte] using h.replies k i hi x hx u v

omit [Fintype V] in
theorem patch_attempt (σ : Q.Seeds) (s : Stack r L) (A : Q.Stamps) (x : V)
    (hk : (s.length,x) ∈ keys) :
    (R.patch D keys).attempt σ s A x = D.attempt σ s A x := by
  classical
  funext e
  simp only [attempt,patch,hk,↓reduceIte]

theorem patch_step (σ : Q.Seeds) (f : V ↪ Bits r) (a : Q.Control r L)
    (ha : ∀ key ∈ a.visit, key ∉ keys) :
    ((R.patch D keys).calls σ f).step a = (R.calls σ f).step a := by
  classical
  rcases a with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    have hn := ha (s.length,x) (by simp [Control.visit])
    have he : (R.patch D keys).attempt σ s A x = R.attempt σ s A x := by
      funext e
      simp only [attempt,patch,hn,↓reduceIte]
    have hcode : ((R.patch D keys).calls σ f).code s A x = (R.calls σ f).code s A x := by
      change ((R.calls σ f).boundary s A x).bind ((R.patch D keys).attempt σ s A x) = _
      rw [he]; rfl
    simp only [Calls.step,hcode]
    rfl
  | back =>
    rcases s with _ | ⟨_ | _ | n,t⟩ <;> rfl

theorem patch_load (σ : Q.Seeds) (f : V ↪ Bits r) (c : V → ℕ) :
    ((R.patch D keys).calls σ f).queryLoad σ c = (R.calls σ f).queryLoad σ c := by
  funext a
  rcases a with ⟨phase,s,A,x⟩
  cases phase with
  | enter => rfl
  | back => rcases s with _ | ⟨_ | _ | n,t⟩ <;> rfl

variable {R keys} {a b : Q.Control r L} {out : List V} {ts : List (ℕ × V)}

theorem patch_run (h : (R.calls σ f).Run a b out ts)
    (hf : ∀ key ∈ keys, key ∉ ts) :
    let C := (R.patch D keys).calls σ f
    C.Run a b out ts ∧
      C.trace (Calls.duration a b ts) a = (R.calls σ f).trace (Calls.duration a b ts) a := by
  intro C
  induction h with
  | done x => exact ⟨.done _,by simp [Calls.duration,Calls.trace]⟩
  | @more a b d out head ts step rest ih =>
    have he : C.step a = some (b,head) := by
      rw [show C.step a = _ from R.patch_step D keys σ f a
        (fun k hk hm => hf k hm (List.mem_append_left _ hk)),step]
    obtain ⟨run,eq⟩ := ih (fun k hk ht => hf k hk (List.mem_append_right _ ht))
    exact ⟨.more he run,by rw [run.trace_more he,rest.trace_more step,eq]⟩

/-- A new entry's replies can be selected after the entire earlier
execution, preserving both its observations and every scheduled fee. -/
theorem patch_prefix {m B : ℕ} {write : Bool}
    (h : (R.calls σ f).Guarded B write a 0 b m out ts)
    (hf : ∀ key ∈ keys, key ∉ ts) (c : V → ℕ) :
    let C := (R.patch D keys).calls σ f
    C.Guarded B write a 0 b m out ts ∧
      C.trace (Calls.duration a b ts) a = (R.calls σ f).trace (Calls.duration a b ts) a ∧
      C.totalLoad σ c a b ts = (R.calls σ f).totalLoad σ c a b ts := by
  intro C
  obtain ⟨o,raw,rfl,rfl,hb⟩ := h.erase (Nat.zero_le _)
  obtain ⟨run,eq⟩ := patch_run D raw hf
  refine ⟨run.within write hb,eq,?_⟩
  unfold Calls.totalLoad
  rw [eq,patch_load]

end PathPrinting.Forest.CutPlan.Answers
