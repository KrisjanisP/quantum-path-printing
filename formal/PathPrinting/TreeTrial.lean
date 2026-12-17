module

public import PathPrinting.TreeLaunch

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Paid Confidence

/-- Two independent seed draws. During `front` even keys of absent
edges are functions only of the first seed. -/
structure Roll (V X Y : Type) where
  first : Paid X
  more : Paid Y
  old : X → Deck V
  fresh : X → Y → Deck V
  decode : ℕ → V × V
  d : ℕ
  n : ℕ
  w : ℕ
  J : ℕ
  L : ℕ
  K : ℕ
  H : ℕ

namespace Roll
variable {V X Y : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y : V} {C : Dial V} {r : Roll V X Y}
    {M R : ℕ} {u v A α β γ : ℝ} {live : Prop}

def pick (r : Roll V X Y) (C : Dial V) (G : SimpleGraph V) (x y : V) (a : X) :=
  front C.P C.c r.J r.L C.i G ((r.old a).graph G) (r.old a).key r.d r.decode r.n x y

def run (r : Roll V X Y) (C : Dial V) (G : SimpleGraph V) (x y : V) : Paid (Option (V × V)) :=
  (stage r.first r.more (r.pick C G x y)).seq fun
    | (_,_,none) => ret none
    | (a,b,some e) =>
      let D := r.fresh a b
      finish C.P C.c r.L r.K r.H C.i G (D.graph G) D.key r.d r.decode r.n r.w x y e

def probes (r : Roll V X Y) := frontFee r.d r.n + 2*sideFee r.d r.n r.w

omit [DecidableEq V] in
structure Setup (r : Roll V X Y) (C : Dial V) (G : SimpleGraph V) (x y : V)
    (M R : ℕ) (A : ℝ) : Prop where
  clock : Tuned G x y C.c M C.P C.i A
  rank : Bounded (core G x y) r.w
  distinct : x ≠ y
  near : Near G x y r.J
  pos : 1 ≤ r.J
  short : r.J ≤ r.L
  space : Room r.L r.K R r.H M
  test : 5*C.P.θ < 1/24
  voltage : ((r.w:ℝ)+1)*(400*r.L*C.P.θ) ≤ G.dist x y

structure Initial (r : Roll V X Y) (G : SimpleGraph V) (x y : V)
    (live : Prop) (v β : ℝ) (a : X) : Prop where
  fits : Fits ((r.old a).graph G) (r.old a).key r.d r.decode
  path : FirstRoute ((r.old a).graph G) (r.old a).key x y r.L r.n
  survive : live → Near ((r.old a).graph G) x y r.J
  draw : Meets r.more (fun _ => True) v β
  restore : ∀ e : V × V, (core G x y).Adj e.1 e.2 →
    Meets r.more (fun b => live → CoversEdge G ((r.fresh a b).graph G) x y r.L r.K e) v β

structure Final (r : Roll V X Y) (G : SimpleGraph V) (x y : V)
    (R : ℕ) (z : X × Y) : Prop where
  extend : Extends (r.old z.1) (r.fresh z.1 z.2)
  fits : Fits ((r.fresh z.1 z.2).graph G) (r.fresh z.1 z.2).key r.d r.decode
  limits : Limits G ((r.fresh z.1 z.2).graph G) x y (r.fresh z.1 z.2).key
    r.L ((r.w+1)*(2*r.K)) R r.H r.n

/-- The conditional hypothesis concerns only survival for the block
selected by the first measurement. The final path and depth hypotheses
are charged under the original pair of independent seeds. -/
theorem run_meets (h : r.Setup C G x y M R A) (hb : 0 ≤ β)
    (hi : Meets r.first (r.Initial G x y live v β) u α)
    (hf : miss (seeds r.first r.more) (r.Final G x y R) ≤ γ) :
    Meets (r.run C G x y) (Trial live (Balanced G x y r.w))
      (u+v+r.probes*A) (α+β+γ+r.probes*C.P.η) := by
  obtain ⟨f,hf'⟩ := potential_exists h.distinct G
  have ha := h.clock.nonneg
  have hη := h.clock.precision.risk
  have hl := h.space.initial
  let valid (a : X) := Trial (Near ((r.old a).graph G) x y r.J)
    (Selected (tree ((r.old a).graph G) (r.old a).key) x y f r.L)
  let backup (a : X) (e : Option (V × V)) (b : Y) := ∀ j, e = some j →
    live → CoversEdge G ((r.fresh a b).graph G) x y r.L r.K j
  have hp (a : X) (hi : r.Initial G x y live v β a) :
      Meets (r.pick C G x y a) (valid a) (frontFee r.d r.n*A) (frontFee r.d r.n*C.P.η) :=
    front_meets h.clock h.rank hf' h.distinct h.near ((r.old a).sub G) hi.fits hi.path
      h.pos h.short (by omega) h.test h.voltage
  have hq : ∀ a, r.Initial G x y live v β a → ∀ e, valid a e → Meets r.more (backup a e) v β := by
    rintro a hi (_|e) he
    · exact hi.draw.weaken (fun _ _ _ h => by contradiction) le_rfl le_rfl
    · have hsel : Selected (tree ((r.old a).graph G) (r.old a).key) x y f r.L e := he
      apply (hi.restore e (hsel.edge ((tree_le _ _).trans ((r.old a).sub G)))).weaken _ le_rfl le_rfl
      rintro b hb j h
      exact Option.some.inj h ▸ hb
  have cost : u+v+r.probes*A = u+(frontFee r.d r.n*A+v)+2*sideFee r.d r.n r.w*A := by
    unfold probes; push_cast; ring
  have err : α+β+γ+r.probes*C.P.η =
      α+(frontFee r.d r.n*C.P.η+β)+γ+2*sideFee r.d r.n r.w*C.P.η := by
    unfold probes; push_cast; ring
  rw [run,cost,err]
  apply (stage_meets (by positivity) hb hi hp hq hf).seq (by positivity)
  rintro ⟨a,b,_|e⟩ ⟨ha',he,hc,hd⟩
  · exact ret_meets (fun h => he (ha'.survive h)) (by positivity) (by positivity)
  · have hs : Selected (tree ((r.old a).graph G) (r.old a).key) x y f r.L e := he
    apply (finish_meets h.clock h.rank hf' h.distinct ((r.fresh a b).sub G)
      hd.fits hd.limits h.space h.test (hs.lift (hd.extend.keep G))).weaken _ le_rfl le_rfl
    rintro (_|out) ho
    · exact fun h => ho (hc e rfl h)
    · exact ho

theorem retries (h : r.Setup C G x y M R A) {ρ σ : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hr : 0 ≤ ρ) (hs : 0 ≤ σ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hi : Meets r.first (r.Initial G x y False v β) u α)
    (hl : Meets r.first (r.Initial G x y True v σ) u ρ)
    (hf : miss (seeds r.first r.more) (r.Final G x y R) ≤ γ) (k : ℕ) :
    Meets (retryNone (r.run C G x y) k) (Trial True (Balanced G x y r.w))
      (k*(u+v+r.probes*A))
      (k*(α+β+γ+r.probes*C.P.η)+(ρ+σ+γ+r.probes*C.P.η)^k) := by
  have := h.clock.nonneg
  have := h.clock.precision.risk
  exact retryNone_meets (by positivity) (by positivity) (by positivity)
    (run_meets h hb hi hf) (run_meets h hs hl hf) k

end Roll
end PathPrinting.Blocks.Kruskal
