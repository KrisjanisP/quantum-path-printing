module

public import PathPrinting.ReversibleBasis
public import PathPrinting.ReversibleOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Ripple
variable {b : ℕ} {H : Type}

def Code.perm (p : Code b) : Equiv.Perm (Label b) where
  toFun := p.run
  invFun := Code.run p.reverse
  left_inv := p.reverse_run
  right_inv x := by simpa using Code.reverse_run p.reverse x

def Code.wave (p : Code b) (x : Label b → H) := permute p.perm x

theorem Code.wave_append (p q : Code b) (x : Label b → H) :
    Code.wave (p ++ q) x = q.wave (p.wave x) := by
  funext y
  change x (Code.run (p ++ q).reverse y) = x (Code.run p.reverse (Code.run q.reverse y))
  simp only [List.reverse_append,Code.run,List.foldl_append]

theorem Code.wave_unitary (p : Code b) (v : EuclideanSpace ℂ (Label b)) :
    ⇑(permute_unitary p.perm v) = p.wave v :=
  funext (permute_unitary_apply p.perm v)

abbrev Pair (b : ℕ) := Fin (2^b) × Bool

def clean (b : ℕ) : Pair b ↪ Label b :=
  ⟨fun x => blank x.1 x.2, fun _ _ h => congrArg (fun y => (y.1,y.2.2)) h⟩

def flip (g : Fin (2^b) → Bool) : Equiv.Perm (Pair b) where
  toFun x := (x.1,x.2 ^^ g x.1)
  invFun x := (x.1,x.2 ^^ g x.1)
  left_inv x := by simp
  right_inv x := by simp

variable [Zero H]

/-- Exact on the whole amplitude array. In particular there is no
amplitude on any dirty carry bit at the end of the scan. -/
theorem clean_wave (p : Code b) (g : Fin (2^b) → Bool)
    (h : ∀ j t, p.run (blank j t) = blank j (t ^^ g j)) (v : Pair b → H) :
    p.wave (inject (clean b) v) = inject (clean b) (permute (flip g) v) :=
  permute_inject _ p.perm (flip g) (fun x => h x.1 x.2) v

theorem compare_wave {m : ℕ} (hm : m < 2^b) (v : Pair b → H) :
    (program b (borrow m)).wave (inject (clean b) v) =
      inject (clean b) (permute (flip (fun j => decide (j.val < m))) v) :=
  clean_wave _ _ (compare_run hm) _

theorem nonzero_wave (v : Pair b → H) :
    (program b nonzero).wave (inject (clean b) v) =
      inject (clean b) (permute (flip (fun j => decide (j ≠ 0))) v) :=
  clean_wave _ _ nonzero_run _

end PathPrinting.Ripple
