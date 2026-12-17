module

public import PathPrinting.TypedCheck
public import PathPrinting.SharedLeaf

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

variable {V I : Type} {G : SimpleGraph V} {P : Inventory} {a : Fetch V I}

def Socket.neighbor (S : Socket G I) : Fetch V I :=
  fun x i => (S.ask x i).map Prod.fst

theorem Socket.numbered (S : Socket G I) : Numbering G S.neighbor S.slot := by
  intro x i y
  simp only [neighbor,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨z,j⟩,h,rfl⟩
    exact ⟨((S.spec _ _ _ _).mp h).1,((S.spec _ _ _ _).mp h).2.1⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,(S.spec _ _ y (S.slot y x)).mpr ⟨h,rfl,rfl⟩,rfl⟩

theorem Numbering.neighbor {S : Socket G I} (h : Numbering G a S.slot) : a = S.neighbor := by
  funext x i
  exact Option.ext fun y => (h x i y).trans (S.numbered x i y).symm

namespace Channel

variable (S : Socket G I) [Fintype V] [Fintype I] (c : V → ℕ) (b : Bounds)

def plug : Channel (stock S c b) S.neighbor where
  base := S.neighbor
  issue x i := Sum.inr (.verify x i)
  post _ _ := id
  agree _ _ := rfl

/-- Totalize the earlier semantics for an arbitrary, even inconsistent
fetch. The physical compiler uses `plug` directly. -/
def align (a : Fetch V I) : Channel (stock S c b) a := by
  classical
  exact {
    base := S.neighbor
    issue := (plug S c b).issue
    post := if a = S.neighbor then (fun _ _ => id) else (fun x i _ => a x i)
    agree := by intro x i; split <;> simp_all }

theorem align_neighbor : align S c b S.neighbor = plug S c b := by
  simp only [align,↓reduceIte]
  rfl

variable [DecidableEq V]

/-- Keep the physical request unchanged. The new comparison sees only
the current arrow source and the already filtered answer. -/
def delete (u : Channel P a) (g : Sym2 V) : Channel P (Runner.remove a g) where
  base := u.base
  issue := u.issue
  post x i y := (u.post x i y).bind fun v => if s(x,v) ≠ g then some v else none
  agree x i := by simp only [u.agree,Runner.remove,filteredFetch,decide_eq_true_eq]

def stack (u : Channel P a) : (l : List (Spool.Frame V I)) → Channel P (Spool.access a l)
  | [] => u
  | f::l => (stack u l).delete (Spool.key f.edge)

omit [Fintype V] [Fintype I] in
theorem stack_base (u : Channel P a) (l : List (Spool.Frame V I)) :
    (u.stack l).base = u.base := by
  induction l with
  | nil => rfl
  | cons _ l ih => exact ih

end Channel
end PathPrinting.Electrical
