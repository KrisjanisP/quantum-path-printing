module

public import PathPrinting.RailPoint

@[expose] public section
namespace PathPrinting.Hidden.Rail
open Parity

variable {r q b n : ℕ} {u v : Point r q n} {x : Board r q b}

/-- Track the side of the starting color at the left boundary. -/
def side (x : Board r q b) : Point r q n → Bool
  | .inl (s,_) => s
  | .inr (.inl (w,j,a)) => decide (a ≠ twist x w j)
  | _ => false

def height (x : Board r q b) : Point r q n → ℕ
  | .inl (_,i) => i.val
  | .inr (.inl (w,j,a)) =>
    4*r + if side x (rail (n := n) w j a) then q-j.val else j.val
  | _ => 0

def lowerTag (x : Board r q b) (u : Point r q n) :=
  if side x u && widthAt u == 2 then 1 else 0

theorem step_side (w : Row r) (i : Fin q) (a : ZMod 2) :
    side (n := n) x (rail w i.succ (a+digit x w i)) =
      side (n := n) x (rail w i.castSucc a) := by
  simp [side,rail,twist_step]

theorem end_side {w : Row r} (hx : Full x w) (i : Row r) :
    side (n := n) x (rail i (endAt q true) 0) = decide (i ≠ w) := by
  simp only [rail,side,endAt,↓reduceIte,twist_right,hx i]
  by_cases h : i = w <;> simp [h]

theorem across {w : Row r} (hx : Full x w) (h : Link x u v) (he : side x u ≠ side x v) :
    u = hub true (leaf w) ∧ v = rail w (endAt q true) 0 := by
  cases h with
  | fork => exact (he rfl).elim
  | step => exact (he (step_side _ _ _).symm).elim
  | dock s i =>
    cases s
    · exact (he (by simp [hub,rail,side,endAt,twist_left])).elim
    · rw [end_side hx] at he
      have : i = w := by
        by_contra hne
        exact he (by simp [hub,side,hne])
      subst i
      exact ⟨rfl,rfl⟩

/-- A same-side edge points down to a unique tag. At heap vertices
that is the parent tag, and on a track it is the side of the initial color. -/
theorem slopes (h : Link x u v) (he : side x u = side x v) :
    (height x u < height x v ∧ tag v u = lowerTag x v) ∨
    (height x v < height x u ∧ tag u v = lowerTag x u) := by
  cases h with
  | fork s i j hj hp =>
    left
    simp [height,hub,tag,lowerTag,widthAt,show i.val < j.val by omega]
  | dock s w =>
    left
    constructor
    · simp only [height,hub,rail]
      omega
    · simp only [lowerTag,← he]
      cases s <;> simp [hub,rail,tag,side,widthAt]
  | step w i a =>
    have hs := step_side (n := n) (x := x) w i a
    have ht := tag_step (n := n) w i a (a+digit x w i)
    rw [ht.1,ht.2]
    unfold lowerTag
    simp only [rail,height,widthAt] at hs ⊢
    by_cases h₁ : side (n := n) x (rail w i.castSucc a) = true <;>
      simp only [rail] at h₁ <;> simp [hs,h₁]
    omega

theorem descent (h : (graph x).Adj u v) (he : side x u = side x v) :
    height x u ≠ height x v ∧ (height x v < height x u → tag u v = lowerTag x u) := by
  rcases adj.mp h with h | h
  · rcases slopes h he with h|h
    · exact ⟨h.1.ne,fun hl => (h.1.not_ge hl.le).elim⟩
    · exact ⟨h.1.ne',fun _ => h.2⟩
  · rcases slopes h he.symm with h|h
    · exact ⟨h.1.ne',fun _ => h.2⟩
    · exact ⟨h.1.ne,fun hl => (h.1.not_ge hl.le).elim⟩

end PathPrinting.Hidden.Rail
