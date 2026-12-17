module

public import PathPrinting.PortalOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

variable {c : Sheet} {n U : ℕ} [NeZero n] {s : c.Station n} {C : Dial (Fin n)}
    {G : SimpleGraph (Fin n)} {x y a b : Fin n} {S : Set (Fin n)}
    {es : List (Sym2 (Fin n))} {T A : ℝ} {g : Fin n → ℝ}

theorem Spells.meets {arcs : List (Arc (Fin n) (c.Seed n))} {xs : List (Fin n)}
    (h : Spells (repeats s C G es A) arcs xs) (ha : 0 ≤ A) (hp : Precision C.P) :
    Meets (showArcs s C G es arcs) (· = (true,xs)) (arcs.length*A) (arcs.length*c.risk C.P n) := by
  have hr := c.risk_nonneg hp n
  induction h with
  | nil => exact ret_meets rfl (by simp) (by simp)
  | @cons u v z xs rest ys hleg _ ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm _ A,
      add_comm _ (c.risk C.P n)]
    cases z with
    | none =>
      change xs = [v] at hleg
      subst xs
      rw [showArcs]
      exact (ih.weaken (fun _ hz => hz) (le_add_of_nonneg_left ha)
        (le_add_of_nonneg_left hr)).send (by rintro _ rfl; rfl)
    | some z =>
      have h' : Meets (s.print C (sub G es) u v z) (· = (true,xs)) A (c.risk C.P n) := hleg
      rw [showArcs]
      refine h'.seq (by positivity) ?_
      rintro _ rfl
      rw [Scribe.chain,ite_eq_left rfl]
      exact ih.send (by rintro _ rfl; rfl)

def Delivered {V : Type} (G : SimpleGraph V) (a b : V) (r : Bool × List V) :=
  r.1 = true ∧ Route G a b r.2

def cost (c : Sheet) (n : ℕ) (T A : ℝ) :=
  tests c.w*c.cost n T A + width c.w*A

def risk (c : Sheet) (n : ℕ) (P : Settings) :=
  tests c.w*(2/2^c.h:ℝ) + width c.w*c.risk P n

/-- Every winning seed is replayed with fresh probes. The inspection
and replay guarantees apply at different times and are charged separately. -/
theorem Venue.print_meets (h : Venue c C G x y a b S U T g) (s : c.Station n) :
    Meets (print s C G a b) (Delivered G a b) (Portal.cost c n T (c.rate U C g)) (risk c n C.P) := by
  have hr := c.risk_nonneg h.clock.precision n
  have ha := rate_nonneg c C U g
  rw [print_eq,film,Portal.cost,risk]
  refine (h.route_meets s).seq (by positivity) ?_
  rintro (_|⟨es,arcs⟩) hz
  · exact hz.elim
  obtain ⟨hl,hh,p,hp,hsp⟩ := hz
  have ht : Compact c.w (es,arcs) := ⟨hl,hh⟩
  rw [showPlan,ite_eq_left ht]
  have hm := Nat.cast_le (α := ℝ) |>.mpr hh
  exact (hsp.meets ha h.clock.precision).weaken (by rintro _ rfl; exact ⟨rfl,p,hp,rfl⟩)
    (mul_le_mul_of_nonneg_right hm ha) (mul_le_mul_of_nonneg_right hm hr)

end PathPrinting.Blocks.Portal
