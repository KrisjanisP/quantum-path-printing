module

public import PathPrinting.SwapQuery

@[expose] public section
namespace PathPrinting.Physical

variable {d : ℕ}

def loadGate (a : Bool → Word d) (i : Fin d) : Equiv.Perm (Bool × Word d) where
  toFun z := (z.1, fun j => if j = i then z.2 j ^^ a z.1 i else z.2 j)
  invFun z := (z.1, fun j => if j = i then z.2 j ^^ a z.1 i else z.2 j)
  left_inv z := by
    rcases z with ⟨b, w⟩
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j = i
      · subst j
        simp only [↓reduceIte]
        cases w i <;> cases a b i <;> simp_all
      · simp [h]
  right_inv z := by
    rcases z with ⟨b, w⟩
    apply Prod.ext
    · rfl
    · funext j
      by_cases h : j = i
      · subst j
        simp only [↓reduceIte]
        cases w i <;> cases a b i <;> simp_all
      · simp [h]

def loaderGates (a : Bool → Word d) : List (Equiv.Perm (Bool × Word d)) :=
  (List.finRange d).map (loadGate a)

theorem loaderGates_length (a : Bool → Word d) : (loaderGates a).length = d := by
  simp [loaderGates]

def loader (a : Bool → Word d) : Equiv.Perm (Bool × Word d) :=
  (loaderGates a).foldr Equiv.trans (Equiv.refl _)

private theorem fold_load_apply (a : Bool → Word d) (l : List (Fin d))
    (hl : l.Nodup) (b : Bool) (w : Word d) :
    (l.map (loadGate a)).foldr Equiv.trans (Equiv.refl _) (b, w) =
      (b, fun i => if i ∈ l then w i ^^ a b i else w i) := by
  induction l generalizing w with
  | nil => simp
  | cons j l ih =>
    have hn := List.nodup_cons.mp hl
    simp only [List.map_cons, List.foldr_cons, Equiv.trans_apply]
    change (l.map (loadGate a)).foldr Equiv.trans (Equiv.refl _)
      (b, fun k => if k = j then w k ^^ a b j else w k) = _
    rw [ih hn.2]
    apply Prod.ext
    · rfl
    · funext i
      by_cases h : i = j
      · subst i
        simp [hn.1]
      · simp [h]

theorem loader_apply (a : Bool → Word d) (z : Bool × Word d) :
    loader a z = (z.1, xorWord z.2 (a z.1)) := by
  rcases z with ⟨b, w⟩
  rw [loader, loaderGates, fold_load_apply a _ (List.nodup_finRange d)]
  change (b, fun i => if i ∈ List.finRange d then w i ^^ a b i else w i) =
    (b, xorWord w (a b))
  simp only [List.mem_finRange, ↓reduceIte]
  rfl

def clear (i : Fin d) (r : Bool) : Equiv.Perm (Bool × Word d) where
  toFun z := (z.1 ^^ (z.2 i ^^ r), z.2)
  invFun z := (z.1 ^^ (z.2 i ^^ r), z.2)
  left_inv z := by
    rcases z with ⟨b, w⟩
    simp only
    cases h : (w i ^^ r) <;> cases b <;> simp_all
  right_inv z := by
    rcases z with ⟨b, w⟩
    simp only
    cases h : (w i ^^ r) <;> cases b <;> simp_all

def loadPair (a : Bool → Word d) (i : Fin d) :=
  (loader a).trans (clear i (a false i))

theorem loadPair_apply (a : Bool → Word d) (i : Fin d)
    (hi : a false i ≠ a true i) (b : Bool) :
    loadPair a i (b, zero d) = (false, a b) := by
  have hz (b : Bool) : xorWord (zero d) (a b) = a b := by
    funext j
    change (false ^^ a b j) = a b j
    cases a b j <;> rfl
  simp only [loadPair, Equiv.trans_apply, loader_apply, hz]
  cases b <;> cases h0 : a false i <;> cases h1 : a true i <;>
    simp_all [clear]

theorem find_tap (a : Bool ↪ Word d) : ∃ i, a false i ≠ a true i := by
  by_contra h
  have he : a false = a true := by
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  have := a.injective he
  contradiction

end PathPrinting.Physical
