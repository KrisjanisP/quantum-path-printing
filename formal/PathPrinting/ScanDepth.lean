module

public import PathPrinting.DialoguePool
public import PathPrinting.SingleRetry

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Dialogue

variable {Ω A B : Type} {q : Menu Ω}

/-- Every branch makes at most the given number of requests. -/
def Depth : Dialogue q A → ℕ → Prop
  | .stop _, _ => True
  | .ask _ k, d => 0 < d ∧ ∀ a, Depth (k a) (d - 1)

theorem Depth.mono {t : Dialogue q A} {d e : ℕ} (h : Depth t d) (hde : d ≤ e) :
    Depth t e := by
  induction t generalizing d e with
  | stop a => trivial
  | ask i k ih =>
    exact ⟨by have := h.1; omega, fun a => ih a (h.2 a) (by omega)⟩

theorem Depth.bind {t : Dialogue q A} {k : A → Dialogue q B} {d e : ℕ}
    (h : Depth t d) (hk : ∀ a, Depth (k a) e) : Depth (t.bind k) (d + e) := by
  induction t generalizing d with
  | stop a => exact (hk a).mono (by omega)
  | ask i next ih =>
    refine ⟨by have := h.1; omega, fun a => ?_⟩
    exact (ih a (h.2 a)).mono (by have := h.1; omega)

theorem FitsSize.mono {F : ∀ i, Finset (q.Answer i)} {t : Dialogue q A}
    {N M : ℕ} (h : FitsSize F t N) (hNM : N ≤ M) : FitsSize F t M := by
  obtain ⟨U, hU, ht⟩ := h
  exact ⟨U, hU.trans hNM, ht⟩

theorem Depth.size {F : ∀ i, Finset (q.Answer i)} {B : ℕ} {t : Dialogue q A}
    {d : ℕ} (h : Depth t d) (hb : ∀ i, (F i).card ≤ B) :
    FitsSize F t ((B+1)^d) := by
  induction t generalizing d with
  | stop a =>
    exact (FitsSize.stop F a).mono (Nat.one_le_pow _ _ (by omega))
  | ask i k ih =>
    have hp : 1 ≤ (B+1)^(d-1) := Nat.one_le_pow _ _ (by omega)
    have hs := FitsSize.ask (fun a _ => ih a (h.2 a))
    apply hs.mono
    calc
      1 + (F i).card * (B+1)^(d-1) ≤ (B+1)^(d-1) + B * (B+1)^(d-1) :=
        Nat.add_le_add hp (Nat.mul_le_mul_right _ (hb i))
      _ = (B+1) * (B+1)^(d-1) := by ring
      _ = (B+1)^d := by
        conv_rhs => rw [show d = (d-1)+1 by have := h.1; omega, pow_succ]
        exact Nat.mul_comm _ _

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Search

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (i : Q.Clock) (f : Fin (rounds V)) (j : Q.Scale) (x y : V)

theorem draw_depth (t : Fin k) : Dialogue.Depth (Q.drawCheck n k i f j x y t) 6 := by
  have hl (p : Phase V k) (a b : V) : Depth (Q.lengthRead n k p i j a b) 1 := by
    simp [lengthRead, Dialogue.get]
    split <;> simp [Depth]
  have ho (p : Phase V k) (z : G.edgeSet) : Depth (Q.orientScan n k p i x y z) 2 := by
    unfold orientScan
    apply Depth.bind (d := 1) (e := 1)
    · simp [sense, Dialogue.get, Depth]
    · intro b
      split <;> simp [Depth]
      split <;> simp [Dialogue.get, Depth]
  have hj (p : Phase V k) (u v : V) : Depth (Q.judgeScan n k p i j x y u v) 3 := by
    unfold judgeScan
    apply Depth.bind (d := 1) (e := 2) (hl p x y)
    intro total
    apply Depth.bind (d := 1) (e := 1)
    · split
      · trivial
      · exact hl p x u
    · intro left
      apply Depth.bind (d := 1) (e := 0)
      · split
        · trivial
        · exact hl p v y
      · intro right
        trivial
  unfold drawCheck
  refine ⟨by omega, fun d => ?_⟩
  change Depth (Q.attemptScan n k (some (f,.inr t)) i j x y d) 5
  cases d with
  | none => trivial
  | some z =>
    unfold attemptScan
    apply Depth.bind (d := 2) (e := 3) (ho _ z)
    rintro ( _ | ⟨u,v⟩ )
    · trivial
    · exact hj _ u v

theorem hit_depth (b : Bool) (x y : V) : Dialogue.Depth (Q.queryHit n k i f b x y) 1 := by
  unfold queryHit
  split <;> simp [Dialogue.get, Depth]

end PathPrinting.Forest.Search
