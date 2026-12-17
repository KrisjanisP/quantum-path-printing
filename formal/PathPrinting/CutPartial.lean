module

public import PathPrinting.CutFront

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {R : Rules} {μ η ζ : ℝ}

/-- Ordinary recursion only. Record entry into the expensive stage
before any nested comparisons. `stop true` includes an unfinished
abstention, `stop false` includes calls not yet visited. -/
inductive Prefix (V : Type)
  | stop (heavy : Bool)
  | branch (heavy : Bool) (u v : V) (left right : Prefix V)

namespace Prefix

def marked (b : Bool) (D : SimpleGraph V) (x y : V) : List (Visit V) :=
  if b then [⟨D,x,y⟩] else []

def layer : Prefix V → ℕ → SimpleGraph V → V → V → List (Visit V)
  | .stop b, 0, D, x, y => marked b D x y
  | .stop _, _+1, _, _, _ => []
  | .branch b _ _ _ _, 0, D, x, y => marked b D x y
  | .branch _ u v l r, k+1, D, x, y =>
    l.layer k (D.deleteEdges {s(u,v)}) x u ++ r.layer k (D.deleteEdges {s(u,v)}) v y

def Started (η : ℝ) (D : SimpleGraph V) (x y : V) (b : Bool) :=
  b = true → 0 < D.dist x y ∧ Visit.heavy η ⟨D,x,y⟩

/-- Only decisions already made require a correct split. The children
are justified from that decision, not supplied with additional promises. -/
def Valid (η : ℝ) (R : Rules) : Prefix V → SimpleGraph V → V → V → Prop
  | .stop b, D, x, y => Started η D x y b
  | .branch b u v l r, D, x, y => Started η D x y b ∧ Split D x y R (u,v) ∧
    Valid η R l (D.deleteEdges {s(u,v)}) x u ∧ Valid η R r (D.deleteEdges {s(u,v)}) v y

theorem marked_front (hr : D.Reachable x y) {b : Bool} (h : Started η D x y b) :
    Front D x y (marked b D x y) ∧ ∀ t ∈ marked b D x y, Visit.heavy η t := by
  cases b with
  | false => exact ⟨.skip hr,by simp [marked]⟩
  | true => exact ⟨.take (h rfl).1,by simpa [marked] using (h rfl).2⟩

theorem Valid.front {t : Prefix V} (h : t.Valid η R D x y)
    (hp : Witness p μ) (hm : 0 < μ) (hm' : μ ≤ 1) (k : ℕ) :
    Front D x y (t.layer k D x y) ∧ ∀ w ∈ t.layer k D x y, Visit.heavy η w := by
  induction t generalizing D x y k with
  | stop b =>
    cases k with
    | zero => exact marked_front p.reachable h
    | succ k => exact ⟨.skip p.reachable,by simp [layer]⟩
  | branch b u v l r il ir =>
    obtain ⟨hb,hs,hl,hr⟩ := h
    cases k with
    | zero => exact marked_front p.reachable hb
    | succ k =>
      have ho : (p.mapLe (le_refl D)).length = D.dist x y := by simpa using hp.1
      obtain ⟨adj,a,c,_,ha,hc,hlen,_⟩ := hs.children hp hm hm' le_rfl ho
        ⟨.nil,.nil,by simp⟩
      obtain ⟨fa,ga⟩ := il hl ha k
      obtain ⟨fc,gc⟩ := ir hr hc k
      rw [layer]
      refine ⟨.fork (D.deleteEdges_le _) (D.deleteEdges_le _) adj
        (by rw [← ha.1,← hc.1,hlen,hp.1]) fa fc,?_⟩
      intro w hw
      exact (List.mem_append.mp hw).elim (ga w) (gc w)

/-- Every depth in a required backup, including the depth at which
a speculative run is currently paused, is strictly shorter in total
than the issuing call. -/
theorem required_layer {e : D.edgeSet} {t : Prefix V}
    (hp : Witness p μ) (hm : 0 < μ) (hm' : μ ≤ 1) (hl : 0 < p.length)
    (hbad : ¬ OnOptimum D x y e) (hf : NearEdge D x y ζ e)
    (hη : 0 < η) (hz : ζ < η) (h : t.Valid η R (D.deleteEdges {e.val}) x y) (k : ℕ) :
    let d := t.layer k (D.deleteEdges {e.val}) x y
    ((d.map Visit.width).sum:ℝ) ≤ ζ/η*p.length ∧ (d.map Visit.width).sum < p.length := by
  obtain ⟨q,_,_,_,hq,_⟩ := backup_witness hp hl hbad hf
  obtain ⟨hfront,hheavy⟩ := h.front hq hm hm' k
  exact backup_front hp hl hbad hf hη hz hfront hheavy

end Prefix
end PathPrinting.Electrical
