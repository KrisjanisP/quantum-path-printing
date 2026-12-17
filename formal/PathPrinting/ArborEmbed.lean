module

public import PathPrinting.ArborElastic

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Reader

variable {A Z V : Type} {d r l p m : ℕ}

def extend (z : Z) (d r l : ℕ) :
    Attached A (Word d) r l d ↪ Attached (A × Z) (Word d) r l d :=
  ⟨fun (x,a) => (x,a,z),
    fun _ _ h => congrArg (fun v : Attached (A × Z) (Word d) r l d => (v.1,v.2.1)) h⟩

theorem of_extension (R : Reader A d r l) (S : Reader (A × Z) d r l)
    (H : Head V p d) (O : A → Word r) (z : Z) (home : S.home = (R.home,z))
    (moves : ∀ b x a, S.move.eval (fun y => O y.1) b (x,a,z) =
      let v := R.move.eval O b (x,a); (v.1,v.2,z))
    (reads : ∀ b x a, S.read.eval (fun y => O y.1) b (x,a,z) =
      let v := R.read.eval O b (x,a); (v.1,v.2,z))
    (mc : Within m (R.turn H O).1 (S.turn H (fun y => O y.1)).1)
    (rc : Within m (R.decode H O).1 (S.decode H (fun y => O y.1)).1) :
    R.Refines S H O (fun y => O y.1) m := by
  refine ⟨mc,?_,rc,?_⟩
  · funext b x
    have hd : (dock R.home d r l).trans (extend z d r l) = dock S.home d r l := by
      rw [home]
      rfl
    have hm : ∀ i, S.move.eval (fun y => O y.1) b (extend z d r l i) =
        extend z d r l (R.move.eval O b i) := by
      rintro ⟨t,a⟩
      exact moves b t a
    have he (v : Attached A (Word d) r l d → ℝ) (i : Bay d r l) :
        Ripple.inject (extend z d r l) v (i,S.home) = v (i,R.home) := by
      rw [home]
      exact Ripple.inject_apply (extend z d r l) v (i,R.home)
    apply WithLp.ofLp_injective
    funext j
    dsimp only [Reader.turn]
    rw [Script.run_eval,Script.run_eval,← hd,← Ripple.inject_trans,
      Ripple.permute_inject _ _ _ hm]
    simp only [he]
  · funext x
    simp only [Reader.decode,Script.run_eval,home,reads]

end PathPrinting.Physical.Reader
