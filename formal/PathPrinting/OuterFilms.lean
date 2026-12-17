module

public import PathPrinting.PortalPublic
public import PathPrinting.OuterSplit
public import PathPrinting.OuterLanes

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Portal

variable {V E : Type} {M : E → Type}

/-- E is a scale tag. The split returns only that tag and two vertices.
The middle writer is started after the first child completes. -/
structure Engine (V E : Type) (M : E → Type) where
  cut : V → V → Paid (Option (E × V × V))
  ink : (e : E) → V → V → V → V → Scribe V (M e)
  beginAt : ∀ e, M e
  limit : E → ℕ

namespace Engine
variable (c : Engine V E M)

def middle (e : E) (x y a b : V) : Film V :=
  (c.ink e x y a b).run (c.limit e) (c.beginAt e)

def follow (p q : Film V) := p.seq (Scribe.chain q)

theorem follow_assoc (p q r : Film V) :
    follow (follow p q) r = follow p (follow q r) := by
  rw [follow,follow,seq_assoc]
  congr 1
  funext z
  rcases z with ⟨_|_,xs⟩
  · simp [Scribe.chain,ret_seq]
  · simp only [Scribe.chain,ite_true,seq_send,follow,send_seq]
    congr 1
    funext y
    rcases y with ⟨_|_,ys⟩ <;> simp [send_ret,send_send,List.append_assoc]

theorem follow_done (p : Film V) : follow p (ret (true,[])) = p := by
  have hr : Scribe.chain (ret (true,[])) = (ret : Bool × List V → _) := by
    funext z
    rcases z with ⟨_|_,xs⟩ <;> simp [Scribe.chain,send_ret]
  rw [follow,hr,seq_ret]

variable [DecidableEq V]

/-- Reference law of the emitted tail. Exhaustion and a failed split
both halt unsuccessfully. Equal pins need no remaining depth. -/
def film : ℕ → V → V → Film V
  | 0, x, y => ret (decide (x = y),[])
  | k+1, x, y => if x = y then ret (true,[]) else
      (c.cut x y).seq fun
      | none => ret (false,[])
      | some (e,a,b) => follow (film k x a) (follow (c.middle e x y a b) (film k b y))

theorem film_self (x : V) (k : ℕ) : c.film k x x = ret (true,[]) := by
  cases k <;> simp [film]

variable {c} {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {w : ℕ} {f g : Span p.length → ℝ} {δ ε : ℝ}

omit [DecidableEq V] in
def Good (c : Engine V E M) (G : SimpleGraph V) (x y : V) (w : ℕ) (B ε : ℝ) :
    Option (E × V × V) → Prop
  | none => False
  | some (e,a,b) => Balanced G x y w (a,b) ∧ Meets (c.middle e x y a b) (Delivered G a b) B ε

/-- The two prices need hold only for legal intervals. The second is
a guarantee on a fresh computation given the particular cut and tag. -/
structure Reliable (c : Engine V E M) (p : G.Walk s t) (w : ℕ)
    (f g : Span p.length → ℝ) (δ ε : ℝ) : Prop where
  shortest : p.length = G.dist s t
  cutRisk : 0 ≤ δ
  middleRisk : 0 ≤ ε
  valid : ∀ I : Span p.length, Meets (c.cut (p.getVert I.left) (p.getVert I.right))
    (c.Good G (p.getVert I.left) (p.getVert I.right) w (g I) ε) (f I) δ

end Engine
end PathPrinting.Blocks.Outer
