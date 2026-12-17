module

public import PathPrinting.PhysicalControl

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {A X : Type} {r l d m j : ℕ}

def sector {Y : Type} (g : Bool → Equiv.Perm Y) : Equiv.Perm (Bool × Y) where
  toFun z := (z.1,g z.1 z.2)
  invFun z := (z.1,(g z.1).symm z.2)
  left_inv z := Prod.ext rfl ((g z.1).symm_apply_apply _)
  right_inv z := Prod.ext rfl ((g z.1).apply_symm_apply _)

def withHome (home : A) (Y : Type) : Bool × Y ↪ Bool × (Y × A) where
  toFun z := (z.1,z.2,home)
  inj' := fun _ _ h => congrArg (fun z => (z.1,z.2.1)) h

/-- In a coherent superposition of both control values the ordinary
oracle schedule is shared. The temporary address is returned exactly. -/
theorem Computes.coherent {home : A} {g : Family A (Tape X r l d) r}
    (h : Computes home m j g) :
    ∃ f, Network A X r l d m j f ∧
      ∀ O (v : Bool × Tape X r l d → ℂ),
        Ripple.permute (sector (f O)) (Ripple.inject (withHome home _) v) =
          Ripple.inject (withHome home _) (Ripple.permute (sector (g O)) v) := by
  obtain ⟨f,nf,hf⟩ := h
  refine ⟨f,nf,fun O v => Ripple.permute_inject _ _ _ ?_ v⟩
  rintro ⟨b,x⟩
  exact Prod.ext rfl (hf O b x)

theorem Head.coherent {V : Type} {p : ℕ} (H : Head V p d)
    (B : Adapter V A p r l) (s : V) (home : A) :
    ∃ f, Network A (Word d) r l d (H.active*(4*(l+1))) (H.active*(8*(l+1)+3)) f ∧
      ∀ O (v : Bool × Bay d r l → ℂ),
        Ripple.permute (sector (f O)) (Ripple.inject (withHome home _) v) =
          Ripple.inject (withHome home _) (Ripple.permute (sector (H.shift B s O)) v) :=
  (H.shift_cost B s home).coherent

end PathPrinting.Physical
