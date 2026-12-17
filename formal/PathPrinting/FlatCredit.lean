module

public import PathPrinting.FlatState

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

open Flat
variable {V A S : Type} [Fintype V] [Fintype A] [Nonempty A] {a F B w : ℕ}
  {G : SimpleGraph V} {s t : V} {hr : G.Reachable s t} {c : V → ℕ}
  {r : Dispatch V a} {φ : StreamState V a → ℕ}
  {x : StreamState V a} {k : Fin (F+1)} {b m : Fin (B+1)}
  {z : ChoiceAt x} {u v : Register (dispatchBits (Fintype.card V) a)}

theorem startOp_sound {I : S → Prop} {p q : S → ℕ} {y : S} {d : Bool}
    {f : Token A d → S} (h : ∀ i, offered d i → Move I p q y 0 (f i)) :
    Sound I p q y (startOp (V := V) d f) := by
  cases d
  · exact h () trivial
  · exact ⟨Nat.zero_le _,h⟩

theorem Realizes.open_move (h : r.Realizes hr c) (hb : b.val < budgetRange V)
    (hz : offered (streamDraw x) z) :
    Move r.invariant bank (credit φ) (⟨x,k,b,none⟩ : Frame V a F B) 0
      (r.enter x (debit k 1) b z) := by
  obtain ⟨_,_,hf⟩ := h.at_budget x hb
  refine ⟨⟨hb,hz,(hf z).initial⟩,by simp [enter,bank],?_⟩
  simp only [enter,credit,Nat.sub_self]
  omega

theorem paid_move
    (hi : r.invariant (⟨x,k,b,some (z,u,m)⟩ : Frame V a F B))
    (hw : w ≤ m.val) (hp : 0 < w)
    (hv : (r.table x (balance V b.val) z).Residual b.val v (m.val-w)) :
    Move r.invariant bank (credit φ) (⟨x,k,b,some (z,u,m)⟩ : Frame V a F B) w
      ⟨x,k,b,some (z,v,debit m w)⟩ := by
  obtain ⟨hb,hz,hu⟩ := hi
  have := hu.le
  refine ⟨⟨hb,hz,hv⟩,?_,?_⟩ <;> simp only [bank,credit,debit] <;> omega

/-- On returning to the boundary, lift the completed suffix to a
supported tick at the entry budget. The stream credit inequality then
pays for the commit even when that tick has zero price. -/
theorem Realizes.commit_sound (h : r.Realizes hr c)
    (hc : Scribe.Amortized (streamStep hr a c) φ)
    (hi : r.invariant (⟨x,k,b,some (z,u,m)⟩ : Frame V a F B))
    {o : Option (Tick V (StreamState V a))}
    (he : (r.table x (balance V b.val) z).step u = .halt o) :
    Sound r.invariant bank (credit φ) (⟨x,k,b,some (z,u,m)⟩ : Frame V a F B)
      (commit k m o) := by
  rcases o with _ | (d | ⟨write,y⟩)
  · simp [commit,Sound,bank,credit]; omega
  · simp [commit,Sound,bank,credit]; omega
  · obtain ⟨hb,hz,hu⟩ := hi
    obtain ⟨n,ht⟩ := hu.halt he
    have j : r.Journey x b.val (some (.inr (write,y))) (b.val-m.val)
        (n + (streamDraw x).toNat) := ⟨z,hz,n,ht,rfl⟩
    have hp := hc _ _ _ _ (j.more h hb)
    refine ⟨hu.le.trans_lt hb,by simp [bank],?_⟩
    simp only [credit]
    omega

end PathPrinting.Forest.Dispatch
