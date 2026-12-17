module

public import PathPrinting.TickCredit

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {V S : Type}

abbrev Clocked (V S : Type) := S → ℕ → Paid (Option (Tick V S))

def drive (r : Clocked V S) : ℕ → S → ℕ → Paid (Option Bool × List V)
  | 0, _, _ => Paid.ret (some false,[])
  | k+1, x, m => (r x m).bind fun z =>
      match z.1 with
      | none => PMF.pure ((none,[]),m)
      | some (.inl b) => PMF.pure ((some b,[]),z.2)
      | some (.inr (v,y)) =>
        (drive r k y (m-z.2)).map (fun w => (keep v w.1,z.2+w.2))

theorem drive_eq {r : Clocked V S} {step : Scribe V S} {B : ℕ}
    (h : ∀ x m, m < B → r x m = (step x).timeout m)
    (k : ℕ) (x : S) {m : ℕ} (hm : m < B) :
    drive r k x m = step.limited k x m := by
  induction k generalizing x m with
  | zero => rfl
  | succ k ih =>
    rw [drive, limited, h x m hm]
    congr 1
    funext a
    rcases a with ⟨_ | (_ | ⟨v,y⟩),w⟩ <;> simp only
    rw [ih y (lt_of_le_of_lt (Nat.sub_le m w) hm)]

abbrev Journeys (V S : Type) := S → ℕ → Option (Tick V S) → ℕ → ℕ → Prop

inductive History (t : Journeys V S) :
    ℕ → S → ℕ → Page V → ℕ → ℕ → Prop where
  | empty (x : S) (m : ℕ) : History t 0 x m ((some false,[]),0) 0 0
  | abortStep {k m w l : ℕ} {x : S} (h : t x m none w l) :
      History t (k+1) x m ((none,[]),m) 1 l
  | stop {k m w l : ℕ} {x : S} {b : Bool} (h : t x m (some (.inl b)) w l) :
      History t (k+1) x m ((some b,[]),w) 1 l
  | more {k m w l j n : ℕ} {x y : S} {v : Option V} {z : Page V}
      (h : t x m (some (.inr (v,y))) w l)
      (tail : History t k y (m-w) z j n) :
      History t (k+1) x m (keep v z.1,w+z.2) (j+1) (l+n)

theorem drive_support {r : Clocked V S} {t : Journeys V S} {B : ℕ}
    (h : ∀ x m, m < B → ∀ o w, (o,w) ∈ (r x m).support ↔ ∃ l, t x m o w l)
    (k : ℕ) (x : S) {m : ℕ} (hm : m < B) (z : Page V) :
    z ∈ (drive r k x m).support ↔ ∃ j n, History t k x m z j n := by
  induction k generalizing x m z with
  | zero =>
    constructor
    · intro hz
      have he : z = ((some false,[]),0) := by simpa [drive,Paid.ret] using hz
      subst z
      exact ⟨0,0,.empty _ _⟩
    · rintro ⟨j,n,hist⟩
      cases hist
      simp [drive,Paid.ret]
  | succ k ih =>
    constructor
    · intro hz
      rw [drive] at hz
      obtain ⟨a,ha,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      rcases a with ⟨o,w⟩
      obtain ⟨l,hl⟩ := (h x m hm o w).mp ha
      rcases o with _ | (b | ⟨v,y⟩)
      · have he : z = ((none,[]),m) := by simpa using hz
        subst z
        exact ⟨1,l,.abortStep hl⟩
      · have he : z = ((some b,[]),w) := by simpa using hz
        subst z
        exact ⟨1,l,.stop hl⟩
      · obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        obtain ⟨j,n,hs⟩ := (ih y (lt_of_le_of_lt (Nat.sub_le m w) hm) u).mp hu
        exact ⟨j+1,l+n,.more hl hs⟩
    · rintro ⟨j,n,hist⟩
      cases hist with
      | abortStep ht =>
        rw [drive]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,(h _ _ hm _ _).mpr ⟨_,ht⟩,by simp⟩
      | stop ht =>
        rw [drive]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,(h _ _ hm _ _).mpr ⟨_,ht⟩,by simp⟩
      | @more k m w l j n x y v z ht tail =>
        rw [drive]
        refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,(h _ _ hm _ _).mpr ⟨_,ht⟩,?_⟩
        exact (PMF.mem_support_map_iff _ _ _).mpr
          ⟨z,(ih y (lt_of_le_of_lt (Nat.sub_le m w) hm) z).mpr ⟨j,n,tail⟩,rfl⟩

end PathPrinting.Scribe
