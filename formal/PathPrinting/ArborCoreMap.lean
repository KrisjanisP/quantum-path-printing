module

public import PathPrinting.ArborPhasePlug
public import PathPrinting.ArborFiber

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo

variable {I A B C : Type}

abbrev Act (I A : Type) := (I → A → ℝ) → I → A → ℝ

/-- Three successive operations share the data register. Each operation
acts on its own auxiliary bank, leaving the other two in place. -/
def three (f : Act I A) (g : Act I B) (h : Act I C) (x : I → A → B → C → ℝ) :=
  let u := fun i a b c => f (fun j t => x j t b c) i a
  let v := fun i a b c => g (fun j t => u j a t c) i b
  fun i a b c => h (fun j t => v j a b t) i c

variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

def docked (a : A) (b : B) (c : C) (x : I → ℝ) : I → A → B → C → ℝ :=
  fun j p q r => if p = a ∧ q = b ∧ r = c then x j else 0

theorem three_docked {a : A} {b : B} {c : C} {x y z w : I → ℝ}
    {f : Act I A} {g : Act I B} {h : Act I C}
    (hf : f (load a x) = load a y) (hg : g (load b y) = load b z)
    (hh : h (load c z) = load c w)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hh₀ : h 0 = 0) :
    three f g h (docked a b c x) = docked a b c w := by
  have u : (fun i p q r => f (fun j t => docked a b c x j t q r) i p) = docked a b c y := by
    funext i p q r
    by_cases hqr : q = b ∧ r = c
    · simp only [docked,hqr,and_true]
      exact congrFun (congrFun hf i) p
    · simp only [docked,hqr,and_false,ite_false]
      exact congrFun (congrFun hf₀ i) p
  have v : (fun i p q r => g (fun j t => docked a b c y j p t r) i q) = docked a b c z := by
    funext i p q r
    by_cases hp : p = a
    · by_cases hr : r = c
      · simp only [docked,hp,hr,true_and,and_true]
        exact congrFun (congrFun hg i) q
      · simp only [docked,hr,and_false,ite_false]
        exact congrFun (congrFun hg₀ i) q
    · simp only [docked,hp,false_and,ite_false]
      exact congrFun (congrFun hg₀ i) q
  unfold three
  rw [u]
  change (let t := fun i p q r => g (fun j t => docked a b c y j p t r) i q
          fun i p q r => h (fun j s => t j p q s) i r) = _
  rw [v]
  funext i p q r
  by_cases hpq : p = a ∧ q = b
  · simp only [docked,hpq,true_and]
    exact congrFun (congrFun hh i) r
  · simp only [docked,← and_assoc,hpq,false_and,ite_false]
    exact congrFun (congrFun hh₀ i) r

variable {d r l : ℕ}

def transit (e : Equiv.Perm (Bay d r l × A)) : Act (Bay d r l) A :=
  fun x i a => Ripple.permute e (Function.uncurry x) (i,a)

theorem load_dock (a : A) (x : Bay d r l → ℝ) :
    Function.uncurry (load a x) = Ripple.inject (Reader.dock a d r l) x := by
  funext ⟨i,t⟩
  by_cases ht : t = a
  · subst t
    exact (show load a x i a = x i by simp [load]).trans
      (Ripple.inject_apply (Reader.dock a d r l) x i).symm
  · have hm : ¬∃ j, Reader.dock a d r l j = (i,t) := by
      rintro ⟨j,h⟩
      exact ht (congrArg Prod.snd h.symm)
    simp only [Function.uncurry,load,ht,ite_false,Ripple.inject,Function.extend_apply' _ _ _ hm]

theorem transit_load {a : A} {x y : Bay d r l → ℝ} {e : Equiv.Perm (Bay d r l × A)}
    (h : Ripple.permute e (Ripple.inject (Reader.dock a d r l) x) =
      Ripple.inject (Reader.dock a d r l) y) :
    transit e (load a x) = load a y := by
  rw [← load_dock,← load_dock] at h
  exact funext fun i => funext fun b => congrFun h (i,b)

end PathPrinting.Physical.Halo
