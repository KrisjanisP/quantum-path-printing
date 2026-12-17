module

public import PathPrinting.OrientChoice
public import PathPrinting.ContestGraph
public import PathPrinting.LightTune

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Flow GraphFlow Paid Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v : V}
  {p q : D.Walk x y} {e : D.edgeSet} {H L k n : ℕ} {T η ζ Z δ : ℝ}
  {C : Dial V} {R : Rules} {b : Batch}

/-- The direction bit refers to the same reference orientation on every
occurrence, independently of any optimal paths. -/
abbrev Contender (D : SimpleGraph V) := D.edgeSet × Bool

def direction (D : SimpleGraph V) (s : Contender D) :=
  points ((Search.net D).tail s.1) ((Search.net D).head s.1) s.2

omit [Fintype V] in
theorem direction_edge (s : Contender D) :
    s.1.val = s((direction D s).1,(direction D s).2) := by
  rcases s with ⟨e,b⟩
  have he := (Search.net_ok D e).symm
  cases b
  · exact he.trans (Sym2.eq_swap ..)
  · exact he

def Eligible (D : SimpleGraph V) (x y : V) (R : Rules) (ζ : ℝ) (s : Contender D) :=
  NearEdge D x y ζ s.1 ∧ (OnOptimum D x y s.1 → Split D x y R (direction D s))

def Roster (D : SimpleGraph V) (x y : V) (R : Rules) (ζ : ℝ)
    (z : Fin n → Option (Contender D)) :=
  (∀ i s, z i = some s → Eligible D x y R ζ s) ∧
    ∃ i s, z i = some s ∧ OnOptimum D x y s.1

omit [Fintype V] in
theorem AtStep.central (h : AtStep q k u v) (he : e.val = s(u,v))
    (hp : p.length = D.dist x y) (hq : q.length = D.dist x y)
    (hc : centralEdge p η e) : Central q η k := by
  obtain ⟨i,hi,he'⟩ := hc
  obtain ⟨rfl,_⟩ := h.index hq hp hi.1 (he.symm.trans he')
  simpa only [Central,hp,hq] using hi

namespace Dial

/-- Record the direction also on failure of the balance test. Only
`survives` passes a result to the running comparison. -/
abbrev Judgement (D : SimpleGraph V) := Option (Contender D × Bool)

def survives : Judgement D → Option (Contender D)
  | some (s,true) => some s
  | _ => none

def screenEnd (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ)
    (R : Rules) (s : Contender D) :=
  (screening C.P C.c H C.i D x y (direction D s).1 (direction D s).2
    (margin R.q R.γ)).send fun f => some (s,f)

def qualify (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ)
    (R : Rules) : Option D.edgeSet → Paid (Judgement D)
  | none => ret none
  | some e => (C.orient D x y ((Search.net D).tail e) ((Search.net D).head e) H e).seq
      fun z => C.screenEnd D x y H R (e,z)

def Kept (p : D.Walk x y) (R : Rules) (ζ : ℝ) (a : Option D.edgeSet)
    (t : Judgement D) :=
  (∀ s f, t = some (s,f) → a = some s.1 ∧
    (∀ q : D.Walk x y, q.length = D.dist x y → s.1.val ∈ q.edges →
      ∃ i, AtStep q i (direction D s).1 (direction D s).2) ∧
    (f = true → Eligible D x y R ζ s)) ∧
  (∀ e, a = some e → ∃ z f, t = some ((e,z),f) ∧ (centralEdge p R.q e → f = true))

namespace Installed
variable (h : C.Installed G p R L T) (hc : C.Configured p R L b δ)
include h hc

theorem screenEnd_meets (hq : q.length = D.dist x y)
    (hr : Locality.Resists q R.γ) {s : Contender D}
    (hn : NearEdge D x y ζ s.1) (hs : AtStep q k (direction D s).1 (direction D s).2) :
    Meets (C.screenEnd D x y (2^b.K) R s) (Kept p R ζ (some s.1)) (2*T) (2*C.P.η) := by
  have hlen := hq.trans h.shortest.symm
  have hl := hlen.le.trans hc.main
  have hin := inside_walk h.sub q (hl.trans hc.scale)
  have hf := hc.budget.precise.fit
  have hu : ((2^b.K:ℕ):ℝ) ≤ 16*q.length/R.γ := by simpa [hlen] using hc.upper
  have hr' := h.clock.screening h.sub hq hin hr hf.quota_pos hf.gamma hs.1
    hl hu hc.scale hc.angle
  rw [hs.2.1,hs.2.2] at hr'
  apply hr'.send
  rintro f ⟨hyes,hpass⟩
  constructor
  · intro t g ht
    cases ht
    refine ⟨rfl,?_,fun hf' => ⟨hn,fun _ => ⟨q,hq,k,hs,hpass hf'⟩⟩⟩
    intro w hw hem
    obtain ⟨j,hj,hje⟩ := edge_index w hem
    exact ⟨k,(hs.index hq hw hj ((direction_edge s).symm.trans hje.symm)).2⟩
  · intro e he
    cases he
    exact ⟨s.2,f,rfl,fun hm => hyes (hs.central (direction_edge s) h.shortest hq hm)⟩

theorem screenEnd_other {s : Contender D} (hn : NearEdge D x y ζ s.1)
    (hbad : ¬ OnOptimum D x y s.1) :
    Meets (C.screenEnd D x y (2^b.K) R s) (Kept p R ζ (some s.1)) (2*T) (2*C.P.η) := by
  apply (h.clock.screening_cost h.sub (hc.positive.trans_le hc.main) hc.scale
    (direction D s).1 (direction D s).2 (margin R.q R.γ)).send
  intro f _
  refine ⟨?_,?_⟩
  · intro t g ht
    cases ht
    exact ⟨rfl,fun q hq hm => (hbad ⟨q,hq,hm⟩).elim,fun _ =>
      ⟨hn,fun hs => (hbad hs).elim⟩⟩
  · intro e he
    cases he
    exact ⟨s.2,f,rfl,fun hm => (hbad (hm.safe h.shortest)).elim⟩

end Installed
end Dial
end PathPrinting.Electrical
