module

public import PathPrinting.GoodEnd
public import PathPrinting.EndMeter
public import PathPrinting.BandSchedule

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Balls

structure Dial (V : Type) where
  P : Settings
  c : V → ℕ
  i : Fin (P.clocks+1)
  K : ℕ
  g : ℕ

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y u v a b : V}
  {p : D.Walk x y} {C : Dial V} {R : Rules} {L : ℕ} {T : ℝ} {e : D.edgeSet}

namespace Dial
variable (C : Dial V)

def height (D : SimpleGraph V) (s : V × V) :=
  (searchHeight C.P C.c C.i D C.K C.g s.1 s.2).map Prod.fst

def final (D : SimpleGraph V) (e : D.edgeSet) (u : V) (s : V × V) :=
  (C.height D s).bind fun H => endMeter C.P C.c C.i D e u (fun _ => H) s

def heightRisk := ((C.K:ℝ)+1)*C.P.η
def endRisk := C.heightRisk + 2*C.P.η

/-- The requirements for reusing a single calibrated clock in a
filtered graph. No endpoints of an internal bracket are supplied. -/
structure Installed (G : SimpleGraph V) (p : D.Walk x y) (R : Rules) (L : ℕ) (T : ℝ) : Prop where
  clock : Tuned G x y C.c L C.P C.i T
  sub : D ≤ G
  shortest : p.length = D.dist x y
  resists : Locality.Resists p R.γ
  bound : 2^C.K ≤ L
  cap : 2*p.length ≤ (2:ℕ)^C.K
  signal : 5*C.P.θ < 1/24
  dyadic : R.γ = (1/2:ℝ)^C.g
  room : 64*(p.length:ℝ)/R.γ ≤ L

namespace Installed
variable {C : Dial V} (h : C.Installed G p R L T)
include h

theorem inside : Inside G x L p := by
  have : 2*p.length ≤ L := h.cap.trans h.bound
  exact inside_walk h.sub p (by omega)

theorem range (l : D.Walk a b) (hl : l.IsSubwalk p) (hn : 0 < l.length) :
    miss (C.height D (a,b))
      (fun H => l.length ≤ H ∧ (H:ℝ) ≤ 16*l.length/R.γ ∧ 4*H ≤ L) ≤ C.heightRisk :=
  (h.clock.subheight h.sub p h.shortest h.inside h.resists h.bound h.cap h.signal
    h.dyadic h.room l hl hn).reply

theorem end_bound (he : e.val = s(u,v)) : EndBound p e u R.γ (C.final D e u) C.endRisk := by
  intro s l hl hn
  have hη := h.clock.precision.risk
  apply miss_bind (h.range l hl hn) (by positivity : 0 ≤ 2*C.P.η)
  rintro H ⟨hlo,hhi,hL⟩
  exact (miss_mono (fun _ hz => ⟨H,5*C.P.θ,hhi,hz⟩)).trans
    (h.clock.final_read h.sub h.shortest h.inside he h.signal (fun _ => H) s l hl hn hlo hL)

end Installed
end Dial
end PathPrinting.Electrical
