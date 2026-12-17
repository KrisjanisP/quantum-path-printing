module

public import PathPrinting.TreeCharge
public import PathPrinting.TreeRoute
public import PathPrinting.CrossFix

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {key : Sym2 V → ℕ} {x y z o t : V} {L K H M n d : ℕ} {A : ℝ}
    {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)} {decode : ℕ → V × V}

/-- Only a negative comparison in the original punctured graph
certifies a stop. A negative second reply rejects the whole trial. -/
def poll (P : Settings) (c : V → ℕ) (L K H : ℕ) (i : Fin (P.clocks+1))
    (G D : SimpleGraph V) (key : Sym2 V → ℕ) (d : ℕ) (decode : ℕ → V × V)
    (n : ℕ) (x y z : V) : Paid (Reply V) :=
  if z = x ∨ z = y then ret .stop else
    (ask P c (128*L) i (puncture G z) x y).seq fun a =>
      if a then (ask P c K i (puncture D z) x y).seq fun b =>
        if b then (advance P c H i D key d decode n x y z).send Reply.advance
        else ret .reject
      else ret .stop

theorem poll_meets {live : Prop} (h : Tuned G o t c M P i A) (hd : D ≤ G) (hne : x ≠ y)
    (hl : 1 ≤ L) (hk : 1 ≤ K) (hm : 128*L ≤ M) (hj : K ≤ M) (he : 5*P.θ < 1/24)
    (hx : ClockReuse.Ball G o x M) (hy : ClockReuse.Ball G o y M)
    (hs : live → x ≠ z → y ≠ z → Test (puncture G z) x y (128*(L:ℝ)) true →
      ∀ b, Test (puncture D z) x y K b → b = true)
    (ha : x ≠ z → Test (puncture D z) x y K true →
      Meets (advance P c H i D key d decode n x y z)
        (fun m => ∃ a b, Move G (tree D key) x y z m a b) (fee d n*A) (fee d n*P.η)) :
    Meets (poll P c L K H i G D key d decode n x y z)
      (Progress G (tree D key) x y z L live) ((2+fee d n:ℝ)*A) ((2+fee d n:ℝ)*P.η) := by
  have ht := h.nonneg
  have hη := h.precision.risk
  have bill (a : ℝ) : (2+fee d n:ℝ)*a = a+(a+fee d n*a) := by ring
  rw [poll,bill,bill]
  split
  · rename_i hpin
    apply ret_meets _ (by positivity) (by positivity)
    exact hpin.imp id Or.inl
  rename_i hpin
  have hxz : x ≠ z := fun he => hpin (Or.inl he.symm)
  have hyz : y ≠ z := fun he => hpin (Or.inr he.symm)
  apply (ask_meets h (G.deleteEdges_le _) hne (by omega) hm he hx hy).seq (by positivity)
  intro a ht
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  cases a with
  | false =>
    exact ret_meets (ht.stop (by exact_mod_cast hl)) (by positivity) (by positivity)
  | true =>
    simp only [↓reduceIte]
    apply (ask_meets h ((D.deleteEdges_le _).trans hd) hne hk hj he hx hy).seq (by positivity)
    intro b hb
    cases b
    · have hno : ¬live := fun h => Bool.false_ne_true (hs h hxz hyz ht false hb)
      exact ret_meets hno (by positivity) (by positivity)
    · exact (ha hxz hb).send fun _ h => h

end PathPrinting.Blocks.Kruskal
