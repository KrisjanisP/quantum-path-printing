module

public import PathPrinting.BraidLink
public import PathPrinting.BraidFee

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Braid.Setup
open Rail
variable {n r q m : ℕ} (c : Setup r q m)

def price (p : Pick r m) (u v : Point r q n) := fee c.hr c.e p (c.read u,c.read v)

def PaidEdge (p : Pick r m) (u v : Point r q n) :=
  r*r*m ≤ c.price p u v * c.price (inverse p) (c.carry p u) (c.carry p v)

theorem price_symm (p : Pick r m) (u v : Point r q n) :
    c.price p v u = c.price p u v := fee_swap _ _ _ (c.read u,c.read v)

theorem paid_symm {p : Pick r m} {u v : Point r q n} (h : c.PaidEdge p u v) :
    c.PaidEdge p v u := by
  rw [PaidEdge,c.price_symm p,c.price_symm (inverse p)]
  exact h

theorem pay_step (p : Pick r m) (s : Bool) (i : Parity.Row r) (j : Fin q)
    (h : ¬ (Rail.graph (n := n) c.x).Adj
      (c.carry p (spot c.x (home c.hr) s i j.castSucc))
      (c.carry p (spot c.x (home c.hr) s i j.succ))) :
    c.PaidEdge (n := n) p (spot c.x (home c.hr) s i j.castSucc)
      (spot c.x (home c.hr) s i j.succ) := by
  let l := (s,i)
  let u := c.place (n := n) (l,j.val) j.castSucc.isLt
  let v := c.place (n := n) (l,j.val+1) j.succ.isLt
  change ¬ (Rail.graph c.x).Adj (c.carry p u) (c.carry p v) at h
  change c.PaidEdge p u v
  rcases c.shift_step p l j.val j.succ.isLt with he|⟨t,a,h₁,h₂⟩
  · unfold u v at h
    rw [c.carry_place,c.carry_place] at h
    exact (h (c.next_adj _ _ he)).elim
  · simp only [PaidEdge,price,u,v,c.carry_place,c.read_place,h₁,h₂]
    exact fee_product c.hr c.e p t a

/-- Every lost adjacency carries a cut charge on the old side and a
splice charge on the new side, in either matrix orientation. -/
theorem pay_link (p : Pick r m) {u v : Point r q n} (h : Link c.x u v)
    (hn : ¬ (Rail.graph c.x).Adj (c.carry p u) (c.carry p v)) : c.PaidEdge p u v := by
  cases h with
  | fork s i j hj he => exact (hn (c.fork_adj p s i j hj he)).elim
  | dock s i => exact (hn (c.dock_adj p s i)).elim
  | step i j a =>
    obtain ⟨s,l,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := step_spots (n := n) c.x (home c.hr) i j a
    · rw [h₁,h₂] at hn ⊢
      exact c.pay_step _ _ _ _ hn
    · rw [h₁,h₂] at hn ⊢
      exact c.paid_symm (c.pay_step _ _ _ _ (fun h => hn h.symm))

theorem pay_edge (p : Pick r m) {u v : Point r q n} (h : (Rail.graph c.x).Adj u v)
    (hn : ¬ (Rail.graph c.x).Adj (c.carry p u) (c.carry p v)) : c.PaidEdge p u v := by
  rcases Rail.adj.mp h with he|he
  · exact c.pay_link p he hn
  · exact c.paid_symm (c.pay_link p he (fun h => hn h.symm))

end PathPrinting.Hidden.Braid.Setup
