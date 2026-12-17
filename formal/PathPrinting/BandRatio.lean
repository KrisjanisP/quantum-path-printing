module

public import PathPrinting.BandClock

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y a b u v : V}
  {p : D.Walk a b} {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}
  {L H : ℕ} {T : ℝ} {N : Net V D.edgeSet} {F : D.edgeSet → ℝ} {f : V → ℝ}

/-- Skip the measurement on identical pins. Its signal is exactly one. -/
def ratio (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (u v : V) : Paid ℝ := by
  classical
  exact if u = v then ret 1 else P.shared c H i D u v

def coordinate (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (a b v : V) : Paid ℝ :=
  (ratio P c H i D a b).seq fun s =>
    (ratio P c H i D a v).seq fun t =>
      (ratio P c H i D b v).send (decodeZ H s t)

def Inside (G : SimpleGraph V) (x : V) (L : ℕ) (p : D.Walk a b) :=
  ∀ v ∈ p.support, ClockReuse.Ball G x v L

omit [Fintype V] in
theorem inside_walk (hd : D ≤ G) (p : D.Walk x y) (hl : p.length ≤ L) :
    Inside G x L p := by
  intro v hv
  obtain ⟨k,hk,hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rw [← hk]
  apply clockBall_iff.mpr
  let q := (p.take k).mapLe hd
  exact ⟨q.reachable, Nat.cast_le.mpr ((G.dist_le q).trans
    (by simpa [q, Nat.min_eq_left hk'] using hk'.trans hl))⟩

omit [Fintype V] in
theorem Inside.sub {s t : V} {q : D.Walk s t} (h : Inside G x L p)
    (hq : q.IsSubwalk p) : Inside G x L q :=
  fun v hv => h v (hq.support_subset hv)

namespace Tuned

variable (h : Tuned G x y c L P i T)
include h

theorem signal (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hu : ClockReuse.Ball G x u L) (hv : ClockReuse.Ball G x v L)
    (ho : IsOrientation D N) (hF : Electric N u v F) :
    Meets (ratio P c H i D u v) (fun z => |z-H/(H+energy F)| ≤ 5*P.θ) T P.η := by
  unfold ratio
  split
  · rename_i he
    subst v
    obtain ⟨g,hg⟩ := hF.2
    have hz : energy F = 0 := by
      simpa using (potential_diff_eq_energy hF.1 (fun e => Or.inr (congrFun hg e))).symm
    have hpos : (0:ℝ) < H := by exact_mod_cast hh
    apply ret_meets _ h.nonneg h.precision.risk.le
    rw [hz,add_zero,div_self hpos.ne',sub_self,abs_zero]
    exact mul_nonneg (by norm_num) h.precision.pos.le
  · rename_i he
    exact (h.read hd hh hl hu hv).weaken
      (fun _ hz => hz.1 _ (electric_resistance N ho he hF)) le_rfl le_rfl

theorem position (hd : D ≤ G) (hh : 1 ≤ H) (hl : H ≤ L)
    (hin : Inside G x L p) (hp : p.length = D.dist a b) (hlen : p.length ≤ H)
    (ho : IsOrientation D N) (hF : Electric N a b F) (hf : F = grad N f)
    {k : ℕ} (hk : k ≤ p.length) :
    Meets (coordinate P c H i D a b (p.getVert k))
      (fun z => |z - voltage p f k| ≤ 6*H*(5*P.θ)) (3*T) (3*P.η) := by
  have hlo : (p.length:ℝ) ≤ H := by exact_mod_cast hlen
  have he := sub_nonneg.mp (path_deficit_nonneg N ho p (p.isPath_of_length_eq_dist hp) hF)
  obtain ⟨A,B,hA,hB,_,_,hz⟩ := decodeZ_path (by exact_mod_cast hh : (0:ℝ) < H)
    ho hp hk hlo hF hf (he.trans hlo)
  have ha := hin _ p.start_mem_support
  have hb := hin _ p.end_mem_support
  have hv := hin _ (Walk.mem_support_iff_exists_getVert.mpr ⟨k,rfl,hk⟩)
  rw [show 3*T = T+(T+T) by ring, show 3*P.η = P.η+(P.η+P.η) by ring]
  have hη := h.precision.risk.le
  apply (h.signal hd hh hl ha hb ho hF).seq (add_nonneg hη hη)
  intro s hs
  apply (h.signal hd hh hl ha hv ho hA).seq hη
  intro t ht
  apply (h.signal hd hh hl hb hv ho hB).send
  exact fun z he => hz s t z _ hs ht he

end Tuned
end PathPrinting.Electrical
