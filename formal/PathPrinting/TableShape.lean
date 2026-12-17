module

public import PathPrinting.TableStack

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} {A R n : ℕ}

/-- The distance bound allows doubling on every return. A malformed
reply need not describe a walk, so the graph order alone need not suffice. -/
def Small (A R n : ℕ) (g : Grid V) : Prop :=
  g.length ≤ A*A ∧ ∀ e ∈ g, e.2.1 ≤ R*2^n ∧ ∀ l, e.2.2 = .inl l → l.length ≤ R

def Safe (ask : Node V) (A R : ℕ) : Prop :=
  ∀ X Y, X.card ≤ A → Y.card ≤ A → ∀ q i, (q,i) ∈ (ask X Y).support →
    match q with
    | .inl g => Small A R 0 g
    | .inr Z => Z.card ≤ A

theorem Small.empty : Small A R n ([] : Grid V) := by simp [Small]

theorem Small.raise {g : Grid V} (h : Small A R 0 g) (n : ℕ) : Small A R n g := by
  refine ⟨h.1,fun e he => ⟨(h.2 e he).1.trans ?_,(h.2 e he).2⟩⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.zero_le _))

variable [LinearOrder V]

theorem Small.read {g : Grid V} (h : Small A R n g) (x y : V) :
    (getCell g x y).1 ≤ R*2^n := by
  induction g with
  | nil => simp [getCell]
  | cons e g ih =>
    rcases e with ⟨⟨a,b⟩,q⟩
    rw [getCell]
    split
    · exact (h.2 _ List.mem_cons_self).1
    · exact ih ⟨(Nat.le_succ _).trans h.1,fun e he => h.2 e (List.mem_cons_of_mem _ he)⟩

theorem Small.merge {X Z Y : Finset V} {l r : Grid V}
    (hl : Small A R n l) (hr : Small A R n r) (hx : X.card ≤ A) (hy : Y.card ≤ A) :
    Small A R (n+1) (Table.merge X Z Y l r) := by
  unfold Table.merge
  split
  · rename_i hz
    refine ⟨by rw [tabulate_size]; exact Nat.mul_le_mul hx hy,?_⟩
    intro e he
    obtain ⟨x,_,he⟩ := List.mem_flatMap.mp he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
    let z := best Z hz (fun u => (getCell l x u).1 + (getCell r u y).1)
    refine ⟨?_,by simp [joinCell]⟩
    change (getCell l x z).1 + (getCell r z y).1 ≤ _
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_two]
    exact Nat.add_le_add (hl.read x z) (hr.read z y)
  · exact Small.empty

end PathPrinting.Balls.Table
