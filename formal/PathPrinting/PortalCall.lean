module

public import PathPrinting.PortalLocal
public import PathPrinting.PortalMove

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

variable {c : Sheet} {n U : ℕ} [NeZero n] {C : Dial (Fin n)} {G : SimpleGraph (Fin n)}
    {x y a b : Fin n} {S : Set (Fin n)} {es : List (Sym2 (Fin n))}
    {T : ℝ} {g : Fin n → ℝ}

/-- Every restart can move the farthest portal by L. Reserve one
further L for the inspection that ends the last pass. -/
def radius (c : Sheet) := Thin.up (c.H+(c.w+1)*c.L)

theorem radius_binary (c : Sheet) : BinaryHeight (radius c) := ⟨_,rfl⟩

theorem radius_ge (c : Sheet) : c.H+(c.w+1)*c.L ≤ radius c := Thin.le_up _

structure Venue (c : Sheet) (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    (x y a b : Fin n) (S : Set (Fin n)) (U : ℕ) (T : ℝ) (g : Fin n → ℝ) : Prop where
  fits : c.Fits n
  clock : Tuned G x y C.c (radius c) C.P C.i T
  rank : Bounded (core G x y) c.w
  block : Block (core G x y) S
  initial : History G x a b S c.H c.L c.w []
  short : Near G a b c.H
  fine : 5*C.P.θ < 1/24
  limits : c.Limits n U C.P
  canopy : Canopy G C.P C.c c.L g
  cover : ∀ v, ClockReuse.Ball G x v (radius c) → g v = 1

def calls (s : c.Station n) (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    (es : List (Sym2 (Fin n))) : Reader (Fin n) (c.Seed n) :=
  fun u v => s.inspect C (sub G es) u v

def repeats (s : c.Station n) (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    (es : List (Sym2 (Fin n))) (A : ℝ) : Replay (Fin n) (c.Seed n) :=
  fun u v z xs => Meets (s.print C (sub G es) u v z) (· = (true,xs)) A (c.risk C.P n)

omit [NeZero n] in
theorem rate_nonneg (c : Sheet) (C : Dial (Fin n)) (U : ℕ) (g : Fin n → ℝ) :
    0 ≤ c.rate U C g := mul_nonneg (Sheet.tariff_nonneg ..) (Real.sqrt_nonneg _)

omit [NeZero n] in
theorem Venue.cost (h : Venue c C G x y a b S U T g) : 0 ≤ c.cost n T (c.rate U C g) := by
  have := h.clock.nonneg
  have := rate_nonneg c C U g
  unfold Sheet.cost
  positivity

theorem Venue.service (h : Venue c C G x y a b S U T g) (s : c.Station n)
    (hp : History G x a b S c.H c.L c.w es) :
    Service G a b es c.H (repeats s C G es (c.rate U C g))
      (fun e => History G x a b S c.H c.L c.w (e :: es))
      (calls s C G es) (c.cost n T (c.rate U C g)) (2/2^c.h) := by
  refine ⟨h.cost,by positivity,fun _ _ he => hp.edges he,?_⟩
  intro u hu v hv hne
  have room : c.L ≤ radius c := le_trans (by rw [Nat.succ_mul]; omega) (radius_ge c)
  have cover (w : Fin n) (hw : ClockReuse.Ball G x w (c.H+(c.w+1)*c.L:ℕ)) :
      ClockReuse.Ball G x w (radius c) := by
    obtain ⟨p,hp,hl⟩ := hw
    exact ⟨p,hp,hl.trans (by exact_mod_cast radius_ge c)⟩
  have reach (w : Fin n) (hw : w ∈ points a b es) : ClockReuse.Ball G x w (radius c) :=
    cover w (hp.covers hw ⟨.nil,by simp,by simp⟩)
  have hs : c.Setup C G (sub G es) x y u v (radius c) T :=
    ⟨h.fits,h.clock,h.rank,hne,G.deleteEdges_le _,room,reach u hu,reach v hv,h.fine⟩
  refine (s.verified hs h.block (hp.members _ hu) (hp.members _ hv) hp.peel rfl
    h.limits h.canopy (fun z hz => h.cover z (cover z (hp.covers hu hz)))).weaken ?_ le_rfl le_rfl
  rintro (_|_|e|⟨j,z⟩) hy
  · exact hy
  · exact hy
  · exact hp.extend hu hy
  · exact hy

end PathPrinting.Blocks.Portal
