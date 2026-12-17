module

public import PathPrinting.OuterFilms

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Portal

variable {d w i j r u k : ℕ} {δ ε : ℝ} {I : Span d}

def funds (w k i j : ℕ) := (1-fraction w/2)^k * ((j-i:ℕ):ℝ) < 1

theorem child_funds (h : Enough (fraction w) I (k+1))
    (hc : ((j-i:ℕ):ℝ) ≤ (1-fraction w/2)*I.len) : funds w k i j := by
  have hl : 0 ≤ 1-fraction w/2 := by linarith [(fraction_ok w).2]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (pow_nonneg hl _))
  rw [← mul_assoc,← pow_succ]
  exact h

theorem risk_rest (hd : 0 ≤ δ) (he : 0 ≤ ε) (hr : I.left ≤ r)
    (hru : r < u) (hu : u ≤ I.right) :
    ((r-I.left:ℕ):ℝ)*(δ+ε)+(ε+((I.right-u:ℕ):ℝ)*(δ+ε)) ≤ I.len*(δ+ε)-δ := by
  have hl : ((r-I.left:ℕ):ℝ)+((I.right-u:ℕ):ℝ)+1 ≤ I.len := by
    exact_mod_cast (show r-I.left+(I.right-u)+1 ≤ I.len by unfold Span.len; omega)
  linarith only [mul_le_mul_of_nonneg_right hl (add_nonneg hd he)]

variable {V : Type} {G : SimpleGraph V} {s t : V} {p : G.Walk s t}

theorem join_route [Fintype V] (hp : p.length = G.dist s t) (hi : i ≤ r) (hr : r ≤ u)
    (hu : u ≤ j) (hb : j ≤ p.length) {l m q : List V}
    (hl : Route G (p.getVert i) (p.getVert r) l)
    (hm : Route G (p.getVert r) (p.getVert u) m)
    (hq : Route G (p.getVert u) (p.getVert j) q) :
    Route G (p.getVert i) (p.getVert j) (l ++ (m ++ q)) := by
  have h₁ := hu.trans hb
  have h₂ := hr.trans h₁
  refine hl.join (hm.join hq ?_) ?_
  · rw [length hp (hr.trans hu) hb,length hp hr h₁,length hp hu hb]
    omega
  · rw [length hp (hi.trans (hr.trans hu)) hb,length hp hi h₂,length hp (hr.trans hu) hb]
    omega

theorem stack_price {f g : Span d → ℝ} {a b x y : ℝ}
    (ha : a ≤ f I) (hb : b ≤ g I) (hl : Packed (f+g) I.left r k x)
    (hr : Packed (f+g) u I.right k y) (hu : r ≤ u) :
    Packed (f+g) I.left I.right (k+1) (a+(x+(b+y))) := by
  have hp : Layers (f+g) I 1 (a+b) := Layers.one (add_le_add ha hb)
  have ht := hp.stack (Packed.children hl hr hu)
  rw [Nat.add_comm 1,show a+b+(x+y) = a+(x+(b+y)) by ring] at ht
  exact .inr ⟨I.lt,I.bound,ht⟩

namespace Engine

theorem ensures_follow {p q : Film V} {P Q : Bool × List V → ℝ → Prop}
    (h : Ensures p P δ) (ht : ∀ z t, P z t → z.1 = true) (he : 0 ≤ ε)
    (hq : ∀ l t, P l t → Ensures q (fun r s => Q (r.1,l.2 ++ r.2) (t+s)) ε) :
    Ensures (follow p q) Q (δ+ε) := by
  refine h.seq he ?_
  intro l t hl
  rw [Scribe.chain,ite_eq_left (ht l t hl)]
  exact (hq l t hl).send (fun _ _ h => h)

end Engine
end PathPrinting.Blocks.Outer
