module

public import PathPrinting.RequestDeadline
public import PathPrinting.RequestTrace

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type} {P : Pricing}

abbrev Page (V : Type) := (Option Bool × List V) × ℕ

/-- A row of request prices per tick. The log is a proof observation.
Replies at tick boundaries must be supported. Within a tick the branch
condition is structural, allowing even zero-probability replies. -/
inductive Ledger (t : Timed P V S) :
    ℕ → S → ℕ → Page V → List (List ℕ) → Prop where
  | empty (x : S) (m : ℕ) : Ledger t 0 x m ((some false,[]),0) []
  | abortStep {k m w : ℕ} {x : S} {l : List ℕ}
      (hs : (none,w) ∈ (t x m).law.support) (hb : (t x m).Branch none l w) :
      Ledger t (k+1) x m ((none,[]),m) [l]
  | stop {k m w : ℕ} {x : S} {l : List ℕ} {b : Bool}
      (hs : (some (.inl b),w) ∈ (t x m).law.support)
      (hb : (t x m).Branch (some (.inl b)) l w) :
      Ledger t (k+1) x m ((some b,[]),w) [l]
  | more {k m w : ℕ} {x y : S} {l : List ℕ} {ls : List (List ℕ)} {v : Option V} {z : Page V}
      (hs : (some (.inr (v,y)),w) ∈ (t x m).law.support)
      (hb : (t x m).Branch (some (.inr (v,y))) l w)
      (tail : Ledger t k y (m-w) z ls) :
      Ledger t (k+1) x m (keep v z.1,w+z.2) (l::ls)

variable {t : Timed P V S} {k m : ℕ} {x : S} {z : Page V} {ls : List (List ℕ)}

theorem ledger_support (h : z ∈ (execute t k x m).support) :
    ∃ ls, Ledger t k x m z ls := by
  induction k generalizing x m z with
  | zero =>
    have he : z = ((some false,[]),0) := by simpa [execute,Paid.ret] using h
    subst z
    exact ⟨[],.empty _ _⟩
  | succ k ih =>
    rw [execute] at h
    obtain ⟨a,ha,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨l,hl⟩ := Recipe.branch_support _ a ha
    rcases a with ⟨_ | (b | ⟨v,y⟩),w⟩
    · have he : z = ((none,[]),m) := by simpa using h
      subst z; exact ⟨[l],.abortStep ha hl⟩
    · have he : z = ((some b,[]),w) := by simpa using h
      subst z; exact ⟨[l],.stop ha hl⟩
    · obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨ls,hs⟩ := ih hu
      exact ⟨l::ls,.more ha hl hs⟩

theorem Ledger.support (h : Ledger t k x m z ls) : z ∈ (execute t k x m).support := by
  induction h with
  | empty => simp [execute,Paid.ret]
  | abortStep hs _ =>
    rw [execute]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,hs,by simp⟩
  | stop hs _ =>
    rw [execute]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,hs,by simp⟩
  | more hs _ _ ih =>
    rw [execute]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,hs,?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_,ih,rfl⟩

theorem Ledger.resources (h : Ledger t k x m z ls) (ht : ∀ x m, (t x m).Within m) :
    ls.flatten.sum ≤ z.2 ∧ (ls.flatten.filter (fun j => 0 < j)).length ≤ z.2 ∧
      z.2 ≤ m ∧ z.1.2.length ≤ ls.length ∧ ls.length ≤ k := by
  induction h with
  | empty => simp
  | abortStep _ hb =>
    have hc := hb.cost (ht _ _)
    have hp := hb.paid
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,List.length_nil]
    omega
  | stop _ hb =>
    have hc := hb.cost (ht _ _)
    have hp := hb.paid
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,List.length_nil]
    omega
  | @more k m w x y l ls v z _ hb _ ih =>
    have hc := hb.cost (ht _ _)
    have hp := hb.paid
    have hv : v.toList.length ≤ 1 := by cases v <;> simp
    simp only [keep,List.flatten_cons,List.sum_append,List.filter_append,
      List.length_append,List.length_cons]
    omega

end PathPrinting.Scribe
