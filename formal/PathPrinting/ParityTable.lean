module

public import PathPrinting.HiddenBound
public import PathPrinting.Toeplitz

@[expose] public section
namespace PathPrinting.Hidden.Parity

/-- Split the rows into two equal classes. A rival is chosen from the
opposite class, so the two distinguished rows are always different. -/
abbrev Row (r : ℕ) := Bool × Fin r
abbrev Board (r q b : ℕ) := Row r → Tape q b
abbrev Key (r q b : ℕ) := Row r × Site q b

variable {r q b : ℕ} {I A R : Type}

def parity (x : Tape q b) : ZMod 2 := ∑ i, if (x i).1 then 1 else 0

def Full (x : Board r q b) (w : Row r) : Prop :=
  ∀ i, parity (x i) = if i = w then 0 else 1

def Blank (x : Board r q b) : Prop := ∀ i, parity (x i) = 1

instance (x : Board r q b) (w : Row r) : Decidable (Full x w) := by unfold Full; infer_instance
instance (x : Board r q b) : Decidable (Blank x) := by unfold Blank; infer_instance

/-- The successful answer can reveal more than the exceptional row. -/
def Reveals (answer : Board r q b → R) : Prop :=
  ∀ x y i j, Full x i → Full y j → i ≠ j → answer x ≠ answer y

def look (x : Board r q b) (k : Key r q b) : Option Bool := peek (x k.1) k.2

structure Access (O : Board r q b → I → A) where
  site : I → Option (Key r q b)
  agree : ∀ x y i, (site i).bind (look x) = (site i).bind (look y) → O x i = O y i

theorem parity_move (x : Tape q b) (k : Site q b) : parity (move (x,k)) = parity x + 1 := by
  have he (j : Fin q) : (if (move (x,k) j).1 then (1:ZMod 2) else 0) =
      (if (x j).1 then 1 else 0) + if j = k.1 then 1 else 0 := by
    by_cases hj : j = k.1
    · subst j
      simp [move]
      cases (x k.1).1 <;> decide
    · simp [move,hj]
  unfold parity
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

def plant (x : Board r q b) (w : Row r) (j : Fin q) :=
  Function.update x w (move (x w,j,(x w j).2))

theorem plant_full {x : Board r q b} (h : Blank x) (w : Row r) (j : Fin q) :
    Full (plant x w j) w := by
  intro i
  by_cases he : i = w
  · subst i
    simp only [plant,Function.update_self,parity_move,h w,eq_self,↓reduceIte]
    decide
  · simp [plant,he,h i]

theorem blank_exists (r : ℕ) (hq : 0 < q) (hb : 0 < b) : ∃ x : Board r q b, Blank x := by
  let j : Fin q := ⟨0,hq⟩
  refine ⟨fun _ i => (decide (i = j),⟨0,hb⟩),fun _ => ?_⟩
  simp [parity]

theorem different_site {O : Board r q b → I → A} (p : Access O) {x y : Board r q b}
    {i : I} (h : O x i ≠ O y i) : ∃ a, p.site i = some a ∧ look x a ≠ look y a := by
  cases he : p.site i with
  | none => exact (h (p.agree _ _ _ (by rw [he]; rfl))).elim
  | some a => exact ⟨a,rfl,fun e => h (p.agree _ _ _ (by simpa only [he,Option.bind_some]))⟩

abbrev Base (r q b : ℕ) := {x : Board r q b // Blank x}
abbrev Input (r q b : ℕ) := {x : Board r q b × Row r // Full x.1 x.2}
abbrev Draw (r q b : ℕ) := Fin r × Site q b × Site q b

def other (w : Row r) (j : Fin r) : Row r := (!w.1,j)

theorem other_ne (w : Row r) (j : Fin r) : other w j ≠ w :=
  fun h => (Bool.not_eq_self w.1).mp (congrArg Prod.fst h)

theorem inhabited (hr : 0 < r) (hq : 0 < q) (hb : 0 < b) : Nonempty (Input r q b) := by
  obtain ⟨x,hx⟩ := blank_exists r hq hb
  exact ⟨⟨(_, _),plant_full hx (true,⟨0,hr⟩) ⟨0,hq⟩⟩⟩

end PathPrinting.Hidden.Parity
