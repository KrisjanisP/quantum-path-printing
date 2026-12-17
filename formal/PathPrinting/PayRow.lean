module

public import PathPrinting.PayShift
public import PathPrinting.BallReadRows
public import PathPrinting.BallScreenCode
public import PathPrinting.GuardSight
public import PathPrinting.UnitPrice

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid Confidence Schedule Balls SimpleGraph

theorem Builds.reply {A : Type} {p : Paid A} {Q : Pricing} {w : ℕ}
    (h : Builds Q p) (hw : Bound p w) : Takes Q w (p.map Prod.fst) := by
  simpa only [Takes,ticket,PMF.map_comp,Function.comp_def] using h.reprice (fun _ => w) hw

theorem Paid.Bound.collect {A : Type} {n a : ℕ} {p : Fin n → Paid A}
    (h : ∀ i, Bound (p i) a) : Bound (Paid.collect n p) (n*a) := by
  induction n with
  | zero => exact ret_bound _ _
  | succ n ih =>
    rw [Paid.collect,Nat.succ_mul,Nat.add_comm (n*a)]
    exact (h 0).seq fun _ => (ih (p := fun i => p i.succ) (fun i => h i.succ)).send _

namespace Electrical
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {c : V → ℕ}

def BinaryHeight (H : ℕ) := ∃ q : ℕ, H = 2^q

theorem BinaryHeight.scale {H : ℕ} (h : BinaryHeight H) (k : ℕ) :
    BinaryHeight (2^k * H) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨k+q,(pow_add _ _ _).symm⟩

/-- A walk request in any subgraph retains the original capacities and
specifies the *exponent* of the height. The last constructor is a fair
bit for choosing an endpoint, charged separately from a walk. -/
inductive Shot (G : SimpleGraph V) (c : V → ℕ) : Pricing where
  | probe (P : Settings) (D : SimpleGraph V) (hd : D ≤ G) (x y : V)
      (q : ℕ) (i : Index P.clocks) :
    Shot G c Bool (P.coin D c x y (2^q) i).toPMF (steps (tick i.1) P.bits)
  | edge (P : Settings) (D : SimpleGraph V) (hd : D ≤ G) (x y : V)
      (q : ℕ) (i : Fin (P.clocks+1)) :
    Shot G c (Option D.edgeSet) (bandEdges P c (2^q) i D x y) (steps (tick i) P.bits)
  | flip : Shot G c Bool (Forest.uniformSymbol Bool) 1

theorem Shot.calibrate (P : Settings) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (q : ℕ) :
    Builds (Shot G c) (P.calibrate G c x y (2^q)) :=
  P.calibrate_builds G c x y _ (Shot.probe P G le_rfl x y q)

namespace Dial
variable (C : Dial V) (hd : D ≤ G) {Q : Pricing} {L : ℕ}

/-- Local ticket requirements. No other settings, subgraphs or heights
are needed for a test on `D`, even when the comparison is erroneous. -/
def Probes (Q : Pricing) (D : SimpleGraph V) (L : ℕ) :=
  ∀ (x y : V) (q : ℕ), q ≤ L →
    Q Bool (C.P.coin D C.c x y (2^q) (C.i,true)).toPMF (steps (tick C.i) C.P.bits)

structure Tickets (Q : Pricing) (D : SimpleGraph V) (L : ℕ) : Prop where
  base : C.Probes Q D L
  deleted : ∀ e : D.edgeSet, C.Probes Q (D.deleteEdges {e.val}) L
  edge : ∀ (x y : V) (q : ℕ), q ≤ L →
    Q (Option D.edgeSet) (bandEdges C.P C.c (2^q) C.i D x y) (steps (tick C.i) C.P.bits)
  flip : Q Bool (Forest.uniformSymbol Bool) 1

theorem tickets (hd : D ≤ G) (L : ℕ) : C.Tickets (Shot G C.c) D L where
  base x y q _ := Shot.probe C.P D hd x y q (C.i,true)
  deleted e x y q _ := Shot.probe C.P _ ((D.deleteEdges_le {e.val}).trans hd) x y q (C.i,true)
  edge x y q _ := Shot.edge C.P D hd x y q C.i
  flip := Shot.flip

def HeightAt (H L : ℕ) := ∃ q : ℕ, H = 2^q ∧ q ≤ L

theorem HeightAt.scale {H k : ℕ} (h : HeightAt H L) : HeightAt (2^k*H) (k+L) := by
  obtain ⟨q,rfl,hq⟩ := h
  exact ⟨k+q,(pow_add _ _ _).symm,by omega⟩

theorem HeightAt.mono {H M : ℕ} (h : HeightAt H L) (hl : L ≤ M) : HeightAt H M := by
  obtain ⟨q,hq,hb⟩ := h
  exact ⟨q,hq,hb.trans hl⟩

def stride := C.P.shots * steps (tick C.i) C.P.bits

omit [Fintype V] in
theorem stride_pos (hp : 0 < C.P.shots) : 0 < C.stride :=
  Nat.mul_pos hp (steps_pos _ (tick_ge _))

theorem edge_with (h : C.Tickets Q D L) (hp : 0 < C.P.shots) (q : ℕ) (hq : q ≤ L) (x y : V) :
    Takes Q C.stride (bandEdges C.P C.c (2^q) C.i D x y) :=
  (Takes.ask (h.edge x y q hq)).weaken (Nat.le_mul_of_pos_left _ hp)

include hd in
theorem edge_takes (hp : 0 < C.P.shots) (q : ℕ) (x y : V) :
    Takes (Shot G C.c) C.stride (bandEdges C.P C.c (2^q) C.i D x y) :=
  C.edge_with (C.tickets hd q) hp q le_rfl x y

theorem shared_with (h : C.Probes Q D L) {H : ℕ} (hH : HeightAt H L) (x y : V) :
    Builds Q (C.P.shared C.c H C.i D x y) := by
  obtain ⟨q,rfl,hq⟩ := hH
  have he := Builds.mean (C.P.coin D C.c x y (2^q) (C.i,true)) (h x y q hq) C.P.shots
  simp only [Settings.shared,Slots.Layout.estimateAt,Paid.send,chargedRow,PMF.map_comp,
    Function.comp_def]
  simp only [ticket,PMF.map_comp,Function.comp_def] at he
  exact he

include hd in
theorem shared_code {H : ℕ} (hH : BinaryHeight H) (x y : V) :
    Builds (Shot G C.c) (C.P.shared C.c H C.i D x y) := by
  obtain ⟨q,rfl⟩ := hH
  exact C.shared_with (C.tickets hd q).base ⟨q,rfl,le_rfl⟩ x y

theorem shared_bound (D : SimpleGraph V) (H : ℕ) (x y : V) :
    Bound (C.P.shared C.c H C.i D x y) C.stride := by
  simp only [Settings.shared,Slots.Layout.estimateAt,Paid.send,chargedRow,PMF.map_comp]
  intro z hz
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact le_rfl

theorem ratio_with (h : C.Probes Q D L) {H : ℕ} (hH : HeightAt H L) (x y : V) :
    Builds Q (ratio C.P C.c H C.i D x y) ∧
      Bound (ratio C.P C.c H C.i D x y) C.stride := by
  unfold ratio
  split
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  · exact ⟨C.shared_with h hH _ _,C.shared_bound _ _ _ _⟩

include hd in
theorem ratio_code {H : ℕ} (hH : BinaryHeight H) (x y : V) :
    Builds (Shot G C.c) (ratio C.P C.c H C.i D x y) ∧
      Bound (ratio C.P C.c H C.i D x y) C.stride := by
  obtain ⟨q,rfl⟩ := hH
  exact C.ratio_with (C.tickets hd q).base ⟨q,rfl,le_rfl⟩ x y

theorem coord_with (h : C.Probes Q D L) {H : ℕ} (hH : HeightAt H L) (x y u : V) :
    Builds Q (coordinate C.P C.c H C.i D x y u) ∧
      Bound (coordinate C.P C.c H C.i D x y u) (3*C.stride) := by
  rw [show 3*C.stride = C.stride+(C.stride+C.stride) by omega]
  obtain ⟨a,a'⟩ := C.ratio_with h hH x y
  obtain ⟨b,b'⟩ := C.ratio_with h hH x u
  obtain ⟨d,d'⟩ := C.ratio_with h hH y u
  exact ⟨a.seq fun _ => b.seq fun _ => d.send _,a'.seq fun _ => b'.seq fun _ => d'.send _⟩

include hd in
theorem coord_code {H : ℕ} (hH : BinaryHeight H) (x y u : V) :
    Builds (Shot G C.c) (coordinate C.P C.c H C.i D x y u) ∧
      Bound (coordinate C.P C.c H C.i D x y u) (3*C.stride) := by
  obtain ⟨q,rfl⟩ := hH
  exact C.coord_with (C.tickets hd q).base ⟨q,rfl,le_rfl⟩ x y u

theorem height_with (h : C.Probes Q D L) (hl : C.K ≤ L) (s : V × V) :
    Takes Q ((C.K+1)*C.stride) (C.height D s) := by
  apply Builds.reply
  · exact (Builds.collect fun i : Fin (C.K+1) =>
      C.shared_with h (H := 2^i.val) ⟨_,rfl,by omega⟩ s.1 s.2).send _
  · exact (Bound.collect fun i => C.shared_bound D (2^i.val) s.1 s.2).send _

include hd in
theorem height_takes (s : V × V) :
    Takes (Shot G C.c) ((C.K+1)*C.stride) (C.height D s) :=
  C.height_with (C.tickets hd C.K).base le_rfl s

end Dial
end Electrical
end PathPrinting
