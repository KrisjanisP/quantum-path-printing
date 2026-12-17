module

public import PathPrinting.PortalChain
public import PathPrinting.PortalCall

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

variable {c : Sheet} {n U : ℕ} [NeZero n] {C : Dial (Fin n)} {G : SimpleGraph (Fin n)}
    {x y a b : Fin n} {S : Set (Fin n)} {es : List (Sym2 (Fin n))}
    {T : ℝ} {g : Fin n → ℝ}

def Found (s : c.Station n) (C : Dial (Fin n)) (G : SimpleGraph (Fin n))
    (a b : Fin n) (A : ℝ) : Option (Plan (Fin n) (c.Seed n)) → Prop
  | none => False
  | some (es,arcs) => es.length ≤ c.w ∧ arcs.length ≤ width c.w ∧
      ∃ p : G.Walk a b, p.length = G.dist a b ∧ Spells (repeats s C G es A) arcs p.support.tail

theorem Venue.search_meets (h : Venue c C G x y a b S U T g) (s : c.Station n)
    (hp : History G x a b S c.H c.L c.w es) (k : ℕ) (hk : c.w < es.length+k) :
    Meets (search (calls s C G) a b c.H k es) (Found s C G a b (c.rate U C g))
      (k*(width c.w*(width c.w*c.cost n T (c.rate U C g))))
      (k*(width c.w*(width c.w*(2/2^c.h:ℝ)))) := by
  have ha := h.cost
  induction k generalizing es with
  | zero => have := hp.count; omega
  | succ k ih =>
    have hs := (h.service s hp).pass_meets h.short
    have hc : ((points a b es).card : ℝ) ≤ width c.w := by
      exact_mod_cast (points_card a b es).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hp.count) 2)
    rw [search,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      add_comm (k * _ : ℝ),add_comm (k * _ : ℝ)]
    refine (hs.weaken (fun _ hz => hz) (by gcongr) (by gcongr)).seq (by positivity) ?_
    rintro (_|e|t) hz
    · exact hz.elim
    · exact ih hz (by rw [List.length_cons]; omega)
    · exact ret_meets ⟨hp.count,recover_size hp.count,Goal.lift hz⟩ (by positivity) (by positivity)

/-- At most w restarts. On success the surviving plan describes an
actual shortest walk with a separately priced replay of every leg. -/
theorem Venue.route_meets (h : Venue c C G x y a b S U T g) (s : c.Station n) :
    Meets (route (calls s C G) a b c.H c.w) (Found s C G a b (c.rate U C g))
      (tests c.w*c.cost n T (c.rate U C g)) (tests c.w*(2/2^c.h:ℝ)) := by
  simpa only [route,tests,Nat.cast_mul,mul_assoc] using
    h.search_meets s h.initial (c.w+1) (by simp)

end PathPrinting.Blocks.Portal
