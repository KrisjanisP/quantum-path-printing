module

public import PathPrinting.PayRow
public import PathPrinting.PayBand
public import PathPrinting.PaySupport
public import PathPrinting.LightLimit

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph Paid

/-- In units of one estimated ratio: height search, resistance and
three ratios for the coordinate. Two independent bands each try m+1
times. A trial pays one draw, one endpoint bit and three ratios. -/
def surveyUnits (K : ℕ) := (K+1)+(1+3)
def jumpUnits (m : ℕ) := 2*((m+1)*(1+(1+3)))

def testUnits (K m n : ℕ) :=
  let r := surveyUnits K
  let b := jumpUnits m
  (r + Nat.clog 2 (n+1)*(b+r) + b) + ((K+1)+(1+1))

variable {V : Type} [Fintype V] {G D : SimpleGraph V} (C : Dial V) (hd : D ≤ G)
  {Q : Pricing} {L : ℕ}

theorem survey_exponent (D : SimpleGraph V) (u : V) (s : V × V) {z : Reading}
    (h : z ∈ (C.survey D u s).support) : ∃ q : ℕ, z.H = 2^q ∧ q ≤ 2+C.K+C.g := by
  unfold survey at h
  obtain ⟨H,hH,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨_,_,hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  exact C.height_exponent D s hH

theorem survey_with (ht : C.Tickets Q D L) (hl : 4+C.K+C.g ≤ L) (u : V) (s : V × V) :
    Takes Q (surveyUnits C.K*C.stride) (C.survey D u s) := by
  rw [surveyUnits,Nat.add_mul,Nat.add_mul 1,one_mul]
  unfold survey
  apply (C.height_with ht.base (by omega) s).bind_on
  intro H hs
  have hh : HeightAt H (2+C.K+C.g) := C.height_exponent D s hs
  have hH := hh.mono (show 2+C.K+C.g ≤ L by omega)
  obtain ⟨a,a'⟩ := C.ratio_with ht.base hH s.1 s.2
  obtain ⟨b,b'⟩ := C.coord_with ht.base hH s.1 s.2 u
  exact (a.reply a').bind fun _ => (b.reply b').map _

theorem final_with (ht : C.Tickets Q D L) (hl : 4+C.K+C.g ≤ L)
    (e : D.edgeSet) (u : V) (s : V × V) :
    Takes Q (((C.K+1)+(1+1))*C.stride) (C.final D e u s) := by
  rw [Nat.add_mul,Nat.add_mul 1,one_mul]
  unfold final
  apply (C.height_with ht.base (by omega) s).bind_on
  intro H hs
  have hh : HeightAt H (2+C.K+C.g) := C.height_exponent D s hs
  have hH := hh.mono (show 2+C.K+C.g ≤ L by omega)
  have h4 : HeightAt (4*H) L := (hh.scale (k := 2)).mono (by omega)
  unfold endMeter
  apply Builds.reply
  · apply (C.shared_with (ht.deleted e) h4 s.1 s.2).seq
    intro a
    split
    · exact (C.shared_with (ht.deleted e) hH s.1 u).send _
    · exact Builds.ret _ _
  · apply (C.shared_bound _ (4*H) s.1 s.2).seq
    intro a
    split
    · exact (C.shared_bound _ H s.1 u).send _
    · exact ret_bound _ _

theorem fire_with (ht : C.Tickets Q D L) (hp : 0 < C.P.shots)
    (R : Rules) (m : ℕ) (s : Frame V) (w : ℝ) :
    HeightAt s.2.H L → Takes Q (jumpUnits m*C.stride) (C.fire D R m s w) := by
  intro hH
  unfold fire guarded
  split
  · rw [jumpUnits,Nat.mul_assoc,Nat.mul_assoc (m+1),Nat.add_mul 1,Nat.add_mul 1,one_mul]
    obtain ⟨q,hq,hqL⟩ := hH
    have he := C.edge_with ht hp q hqL s.1.1 s.1.2
    rw [← hq] at he
    apply Takes.jump he
      ((Takes.ask ht.flip).weaken (C.stride_pos hp))
    intro _ v
    obtain ⟨h,h'⟩ := C.coord_with ht.base (H := s.2.H) ⟨q,hq,hqL⟩ s.1.1 s.1.2 v
    exact h.reply h'
  · exact Takes.pure _ _ _

/-- The supplied tickets realize the exact Boolean law, including exhausted
jumps, failed guards, and short-circuiting the last deletion test. -/
theorem test_with (ht : C.Tickets Q D L) (hl : 4+C.K+C.g ≤ L) (hp : 0 < C.P.shots)
    (R : Rules) (B : ℝ) (m n : ℕ) (x y : V) (e : D.edgeSet) (u : V) :
    Takes Q (testUnits C.K m n*C.stride) (C.test D R B m n x y e u) := by
  let r := surveyUnits C.K
  let b := jumpUnits m
  have hH (s : Frame V) (hs : s.2 ∈ (C.survey D u s.1).support) : HeightAt s.2.H L :=
    (show HeightAt s.2.H (2+C.K+C.g) from C.survey_exponent D u s.1 hs).mono (by omega)
  obtain ⟨hmon,hs⟩ := Takes.monitored_on (C.survey_with ht hl u)
    (step := C.advance D R m) (fun s h => C.fire_with ht hp R m s _ (hH s h))
    (go R B) n (x,y)
  have hloop : Takes Q ((r+Nat.clog 2 (n+1)*(b+r))*C.stride)
      (C.loop D R B m n x y u) := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul b]
    exact hmon
  unfold test
  dsimp only [testUnits]
  rw [Nat.add_mul,Nat.add_mul (_ + _) (jumpUnits m)]
  apply Takes.bind
  · apply hloop.bind_on
    rintro (_|s) ho
    · exact Takes.pure _ _ _
    · rw [conclude,optional]
      split
      · exact C.fire_with ht hp _ _ _ _ (hH s (hs s ho))
      · exact Takes.pure _ _ _
  · rintro (_|s)
    · exact Takes.pure _ _ _
    · exact (C.final_with ht hl e u s).map _

include hd

theorem survey_takes (u : V) (s : V × V) :
    Takes (Shot G C.c) (surveyUnits C.K*C.stride) (C.survey D u s) :=
  C.survey_with (C.tickets hd (4+C.K+C.g)) le_rfl u s

theorem final_takes (e : D.edgeSet) (u : V) (s : V × V) :
    Takes (Shot G C.c) (((C.K+1)+(1+1))*C.stride) (C.final D e u s) :=
  C.final_with (C.tickets hd (4+C.K+C.g)) le_rfl e u s

variable (hp : 0 < C.P.shots)
include hp

theorem fire_takes (R : Rules) (m : ℕ) (s : Frame V) (w : ℝ) :
    BinaryHeight s.2.H → Takes (Shot G C.c) (jumpUnits m*C.stride) (C.fire D R m s w) := by
  rintro ⟨q,hq⟩
  exact C.fire_with (C.tickets hd q) hp R m s w ⟨q,hq,le_rfl⟩

/-- A fixed ticket realizes the exact Boolean law, including exhausted
jumps, failed guards, and short-circuiting the last deletion test. -/
theorem test_takes (R : Rules) (B : ℝ) (m n : ℕ) (x y : V) (e : D.edgeSet) (u : V) :
    Takes (Shot G C.c) (testUnits C.K m n*C.stride) (C.test D R B m n x y e u) :=
  C.test_with (C.tickets hd (4+C.K+C.g)) le_rfl hp R B m n x y e u

end PathPrinting.Electrical.Dial
