module

public import PathPrinting.ParityTable

@[expose] public section
namespace PathPrinting.Hidden.Parity

variable {r q b : ℕ}

def previous (x : Board r q b) (k : Key r q b) : Key r q b :=
  (k.1,k.2.1,(x k.1 k.2.1).2)

private def relocate (x : Board r q b) (k : Key r q b) : Board r q b :=
  Function.update x k.1 (Function.update (x k.1) k.2.1 ((x k.1 k.2.1).1,k.2.2))

private theorem relocate_blank (x : Base r q b) (k : Key r q b) :
    Blank (relocate x.val k) := by
  rcases k with ⟨w,j,l⟩
  intro i
  by_cases hi : i = w
  · subst i
    calc
      parity (relocate x.val (w,j,l) w) = parity (x.val w) := by
        simp only [relocate,Function.update_self,parity]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = j
        · subst t
          simp
        · simp [ht]
      _ = 1 := x.property w
  · simpa [relocate,hi] using x.property i

private def exchangePair (z : Base r q b × Key r q b) : Base r q b × Key r q b :=
  (⟨relocate z.1.val z.2,relocate_blank z.1 z.2⟩,previous z.1.val z.2)

private theorem exchangePair_twice : Function.Involutive (@exchangePair r q b) := by
  rintro ⟨x,w,j,l⟩
  apply Prod.ext
  · apply Subtype.ext
    simp [exchangePair,previous,relocate]
  · simp [exchangePair,previous,relocate]

/-- Exchange the occupied location with the proposed location without flipping the bit. -/
@[no_expose] def exchange (r q b : ℕ) : Equiv.Perm (Base r q b × Key r q b) :=
  Function.Involutive.toPerm exchangePair exchangePair_twice

theorem exchange_key (z : Base r q b × Key r q b) :
    (exchange r q b z).2 = previous z.1.val z.2 := by rfl

theorem exchange_cover (z : Base r q b × Key r q b) (a : Key r q b)
    (h : look z.1.val a ≠ look (exchange r q b z).1.val a) :
    a = z.2 ∨ a = (exchange r q b z).2 := by
  rw [exchange_key]
  change look z.1.val a ≠ look (relocate z.1.val z.2) a at h
  rcases z with ⟨x,w,j,l⟩
  rcases a with ⟨v,i,m⟩
  by_contra! hne
  apply h
  by_cases hv : v = w
  · subst v
    by_cases hi : i = j
    · subst i
      have hnew : l ≠ m := fun e => hne.1 (by simp [e])
      have hold : (x.val w j).2 ≠ m := fun e => hne.2 (by simp [previous,e])
      simp [look,peek,relocate,hnew,hold]
    · simp [look,peek,relocate,hi]
  · simp [look,peek,relocate,hv]

theorem plant_cover (x : Board r q b) (k a : Key r q b)
    (h : look x a ≠ look (plant x k.1 k.2.1) a) : a = previous x k := by
  rcases k with ⟨w,j,l⟩
  rcases a with ⟨v,i,m⟩
  by_contra hne
  apply h
  by_cases hv : v = w
  · subst v
    by_cases hi : i = j
    · subst i
      have hold : (x w j).2 ≠ m := fun e => hne (by simp [previous,e])
      simp [look,peek,plant,move,hold]
    · simp [look,peek,plant,move,hi]
  · simp [look,peek,plant,move,hv]

end PathPrinting.Hidden.Parity
