module

public import PathPrinting.OracleMove

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {A X : Type} {r l d : ℕ}

abbrev Attached (A X : Type) (r l d : ℕ) := Tape X r l d × A
abbrev Family (A S : Type) (r : ℕ) := (A → Word r) → Bool → Equiv.Perm S

/-- Select a reply register by a fixed wire name. The address register
alone is read by the oracle. The enable bit is not an oracle argument. -/
def access (X : Type) (l d : ℕ) (lane : Option (Fin l)) (O : A → Word r) :
    Equiv.Perm (Attached A X r l d) :=
  match lane with
  | none => involutionPerm
      (fun z => ((z.1.1,xorWord z.1.2.1 (O z.2),z.1.2.2),z.2))
      (by intro z; simp [xor_cancel])
  | some i => involutionPerm
      (fun z => ((z.1.1,z.1.2.1,Function.update z.1.2.2 i
        (xorWord (z.1.2.2 i) (O z.2))),z.2))
      (by intro z; simp [xor_cancel])

theorem access_inverse (X : Type) (l d : ℕ) (i : Option (Fin l)) (O : A → Word r) :
    (access X l d i O).symm = access X l d i O := by cases i <;> rfl

/-- Exact counts of ordinary XOR queries and oracle-independent
permutations. The latter are whole local maps, not single-bit gates.
Composition and reversing the sequence preserve a common query schedule
on the two enable sectors. -/
inductive Network (A X : Type) (r l d : ℕ) :
    ℕ → ℕ → Family A (Attached A X r l d) r → Prop where
  | localOp (g : Bool → Equiv.Perm (Attached A X r l d)) :
      Network A X r l d 0 1 (fun _ => g)
  | call (i : Option (Fin l)) :
      Network A X r l d 1 0 (fun O _ => access X l d i O)
  | seq {m n j k f g} : Network A X r l d m j f → Network A X r l d n k g →
      Network A X r l d (m+n) (j+k) (fun O b => (f O b).trans (g O b))
  | rev {m j f} : Network A X r l d m j f →
      Network A X r l d m j (fun O b => (f O b).symm)
  | skip : Network A X r l d 0 0 (fun _ _ => Equiv.refl _)

def Computes (home : A) (m j : ℕ) (g : Family A (Tape X r l d) r) :=
  ∃ f, Network A X r l d m j f ∧ ∀ O b x, f O b (x,home) = (g O b x,home)

namespace Computes
variable {home : A} {m n j k : ℕ} {f g : Family A (Tape X r l d) r}

theorem skip (home : A) :
    Computes (r := r) (l := l) (d := d) (X := X) home 0 0 (fun _ _ => Equiv.refl _) :=
  ⟨_,.skip,fun _ _ _ => rfl⟩

theorem free (home : A) (g : Bool → Equiv.Perm (Tape X r l d)) :
    Computes home 0 1 (fun _ => g) :=
  ⟨_,.localOp (fun b => Equiv.prodCongr (g b) (Equiv.refl _)),fun _ _ _ => rfl⟩

theorem then_do (hf : Computes home m j f) (hg : Computes home n k g) :
    Computes home (m+n) (j+k) (fun O b => (f O b).trans (g O b)) := by
  obtain ⟨_,nf,hf⟩ := hf
  obtain ⟨_,ng,hg⟩ := hg
  refine ⟨_,.seq nf ng,?_⟩
  intro O b x
  simp only [Equiv.trans_apply,hf,hg]

theorem inverse (hf : Computes home m j f) :
    Computes home m j (fun O b => (f O b).symm) := by
  obtain ⟨_,nf,hf⟩ := hf
  refine ⟨_,.rev nf,?_⟩
  intro O b x
  apply (Equiv.symm_apply_eq _).mpr
  rw [hf,Equiv.apply_symm_apply]

end Computes

def routeTap (home : A) (pick : Tape X r l d → A) :
    Equiv.Perm (Attached A X r l d) := by
  classical
  exact involutionPerm (fun z => (z.1,Equiv.swap home (pick z.1) z.2))
    (by intro z; simp)

theorem tap_home (home : A) (pick : Tape X r l d → A) (x : Tape X r l d) :
    routeTap home pick (x,home) = (x,pick x) := by
  classical
  simp [routeTap,involutionPerm]

theorem tap_clear (home : A) (pick : Tape X r l d → A) (x : Tape X r l d) :
    routeTap home pick (x,pick x) = (x,home) := by
  classical
  simp [routeTap,involutionPerm]

theorem routed (home : A) (pick : Tape X r l d → A) (i : Option (Fin l))
    (g : Family A (Tape X r l d) r)
    (h : ∀ O b x, access X l d i O (x,pick x) = (g O b x,pick (g O b x))) :
    Computes home 1 2 g := by
  have hr : Network A X r l d 0 1 (fun _ _ => routeTap home pick) :=
    .localOp (fun _ => routeTap home pick)
  refine ⟨_,.seq (.seq hr (.call i)) hr,?_⟩
  intro O b x
  simp only [Equiv.trans_apply,tap_home,h O b,tap_clear]

end PathPrinting.Physical
