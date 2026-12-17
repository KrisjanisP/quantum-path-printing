module

public import PathPrinting.BandRatio

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y a b : V}
  {p : D.Walk a b} {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}
  {L H : ℕ} {T γ w ε : ℝ} {F : D.edgeSet → ℝ} {f : V → ℝ}

/-- Every failed trial discards the reading. The next trial uses the
same clock with fresh randomness. No path or electric data intervene. -/
def meter (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (a b : V) : BandTest V Unit where
  read _ v := (coordinate P c H i D a b v).map Prod.fst
  resume _ _ := ()

def bandEdges (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (a b : V) :=
  (pair D c a b H).edgeDraw (tick i) P.bits (tick_ge _) H

namespace Tuned

variable (h : Tuned G x y c L P i T)
include h

theorem reliable (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hin : Inside G x L p) (hp : p.length = D.dist a b) (hlen : p.length ≤ H)
    (hF : Electric (Search.net D) a b F) (hf : F = grad (Search.net D) f)
    (hw : 6*H*(5*P.θ) ≤ w/8) :
    (meter P c H i D a b).Reliable p (voltage p f) w (3*P.η) := by
  intro _ k hk
  exact (miss_mono (ok := fun z => |z-voltage p f k| ≤ 6*H*(5*P.θ))
    (fun _ hz => hz.trans hw)).trans
      (h.position hd hh hl hin hp hlen (Search.net_ok D) hF hf hk).reply

theorem bracket (hd : D ≤ G) (hl : H ≤ L)
    (hin : Inside G x L p) (hp : p.length = D.dist a b) (hpos : 0 < p.length)
    (hF : Electric (Search.net D) a b F) (hf : F = grad (Search.net D) f)
    (hg : 0 < γ) (hlen : p.length ≤ H) (hu : (H:ℝ) ≤ 16*p.length/γ)
    (hw : 6*H*(5*P.θ) ≤ w/8) (he : 4*Real.sqrt P.θ + P.θ/8 ≤ ε) :
    Bracket p (Search.net D) F f (meter P c H i D a b)
      (bandEdges P c H i D a b) w γ ε (3*P.η) := by
  have hh : 1 ≤ H := hpos.trans_le hlen
  have hη := h.precision.risk
  refine ⟨hp,Search.net_ok D,hF,hf,?_,h.reliable hd hh hl hin hp hlen hF hf hw,
    by positivity⟩
  exact finite_samples (pair D c a b H) (Search.net_ok D)
    (p := p) (p.isPath_of_length_eq_dist hp) hpos hF hg (by exact_mod_cast hlen) hu
    (tick i) P.bits (tick_ge _) (h.capacity.valid hd a b hh) (weight_nonneg _)
    ((h.draw hd hh hl (hin _ p.start_mem_support) (hin _ p.end_mem_support)).trans he)

end Tuned
end PathPrinting.Electrical
