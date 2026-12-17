module

public import PathPrinting.ArborTotalPulse

@[expose] public section
namespace PathPrinting.Physical.Ingress
set_option autoImplicit false

namespace AddressReset

variable {w : ℕ}

/-- Each selected index stands for one NOT on the address word. -/
def gates (a : Word w) : List (Fin w) := (List.finRange w).filter a

def flip (i : Fin w) (x : Word w) : Word w := Function.update x i (!x i)

def sweep (a x : Word w) : Word w := (gates a).foldl (fun x i => flip i x) x

private theorem fold_get (is : List (Fin w)) (h : is.Nodup) (x : Word w) (j : Fin w) :
    (is.foldl (fun x i => flip i x) x) j = if j ∈ is then !x j else x j := by
  induction is generalizing x with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at h
    rw [List.foldl_cons, ih h.2]
    by_cases e : j = i
    · subst j
      simp [h.1, flip]
    · simp [e, flip]

theorem sweep_eq (a x : Word w) : sweep a x = xorWord x a := by
  funext j
  unfold sweep
  rw [fold_get (gates a) ((List.nodup_finRange w).filter a)]
  simp only [gates, List.mem_filter, List.mem_finRange, true_and, xorWord]
  cases a j <;> cases x j <;> rfl

theorem sweep_involutive (a : Word w) : Function.Involutive (sweep a) := by
  intro x
  rw [sweep_eq,sweep_eq,xor_cancel]

theorem sweep_length (a : Word w) : (gates a).length = (List.finRange w).countP a :=
  List.countP_eq_length_filter.symm

theorem sweep_length_le (a : Word w) : (gates a).length ≤ w := by
  unfold gates
  simpa only [List.length_finRange] using List.length_filter_le a (List.finRange w)

variable {Z R : Type} {u p q : ℕ}

/-- The permutation is implemented by the same NOT sweep in either direction. -/
def socketXor (a : Word (u+p)) : Equiv.Perm (Socket Z R u p q) :=
  let run (z : Socket Z R u p q) : Socket Z R u p q :=
    ((z.1.1,z.1.2.1,sweep a z.1.2.2.1,z.1.2.2.2),z.2)
  involutionPerm run (by
    intro z
    simp only [run,sweep_involutive a z.1.2.2.1])

theorem socketXor_apply (a : Word (u+p)) (z : Socket Z R u p q) :
    socketXor a z = ((z.1.1,z.1.2.1,xorWord z.1.2.2.1 a,z.1.2.2.2),z.2) :=
  congrArg (fun y => ((z.1.1,z.1.2.1,y,z.1.2.2.2),z.2)) (sweep_eq a z.1.2.2.1)

theorem socketXor_involutive (a : Word (u+p)) :
    Function.Involutive (socketXor (Z := Z) (R := R) (q := q) a) := by
  intro z
  exact (socketXor a).symm_apply_apply z

end AddressReset

variable {n u p d r l : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n) (J : Panel n u p d)

def resetKey (P : Selector.Pinout u B) (s : Fin n) : Word (u+p) :=
  P.address (B.first (s,0))

def zeroSocket (C : Chip h B T Z) (F : Guard u G R) (J : Panel n u p d) :
    Socket Z R u p (cells J) :=
  (Selector.blank (zero _),empty C F (cells J))

theorem Leads.socketXor_zero :
    AddressReset.socketXor (resetKey P s) (zeroSocket C F J) = (L.reader F s J).home := by
  have hz : xorWord (zero (u+p)) (resetKey P s) = resetKey P s := by
    funext j
    change (false ^^ resetKey P s j) = resetKey P s j
    cases resetKey P s j <;> rfl
  rw [AddressReset.socketXor_apply]
  change ((_,_,xorWord (zero _) (resetKey P s),_),_) = _
  rw [hz]
  cases J <;> rfl

theorem Leads.socketXor_home :
    AddressReset.socketXor (resetKey P s) (L.reader F s J).home = zeroSocket C F J := by
  rw [← L.socketXor_zero F s J]
  exact AddressReset.socketXor_involutive _ _

end PathPrinting.Physical.Ingress
