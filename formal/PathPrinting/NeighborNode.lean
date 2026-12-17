module

public import PathPrinting.NeighborServe
public import PathPrinting.NeighborGrid
public import PathPrinting.NeighborPlan

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Paid

variable {V : Type} [LinearOrder V] {c : V → ℕ} {B : Bank V c}

/-- Every local exploration, including the predecessor search in the
short branch, now draws from the supplied padded slot bank. -/
def nodeSlots (B : Bank V c) (r b A : ℕ) (α : ℝ) (serve : Service V) : Node V :=
  fun X Y =>
    if h : X.Nonempty ∧ Y.Nonempty then
      let x := X.min' h.1
      let y := Y.min' h.2
      (scan B r A (fun _ => True) x (quickRadius b α)).seq fun a =>
      match a with
      | none => ret (.inl [])
      | some S =>
        if y ∈ S then
          (queryGrid (fun u => findTail B r A u (baseRadius b α)) X Y).send Sum.inl
        else (serve x y).send Sum.inr
    else ret (.inl [])

theorem nodeSlots_leafBound (B : Bank V c) (r b A : ℕ) (α : ℝ)
    (serve : Service V) (m : ℕ) :
    Stream.LeafBound (nodeSlots B r b A α serve) m (baseRadius b α) := by
  apply leafBound_of
  intro x y g i ha l hl
  simp only [nodeSlots,dite_eq_left (show ({x} : Finset V).Nonempty ∧
    ({y} : Finset V).Nonempty by simp)] at ha
  obtain ⟨⟨a,_⟩,_,ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  obtain ⟨⟨q,k⟩,hq,he⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  have he' : q = Sum.inl g := congrArg Prod.fst he
  subst q
  cases a with
  | none =>
    have hg : g = [] := (show g = [] ∧ k = 0 by simpa [ret] using hq).1
    subst g
    simp [getCell] at hl
    simp [hl]
  | some S =>
    dsimp only at hq
    split at hq
    · obtain ⟨⟨g',j⟩,hg,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      have he' : g' = g := Sum.inl.inj (congrArg Prod.fst he)
      subst g'
      exact queryGrid_tail (fun u v _ _ hs => findTail_length B r A u v _ hs)
        hg (by simp) (by simp) hl
    · simp [send] at hq

variable [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {b A : ℕ} {α : ℝ} {P : Settings} {f : Span p.length → V → ℝ}

def Settings.askSlots (P : Settings) (B : Bank V c) (r : ℕ)
    (G : SimpleGraph V) (b A : ℕ) (α : ℝ) :=
  nodeSlots B r b A α (P.serveSlots B r G b A)

theorem Promise.reliableSlots (hw : Promise p b A α)
    (h : P.Ready b A α) (hc : Capacity G c) (hB : CoversGraph B G) (r : ℕ)
    (hp : Profiles p (P.radius b α) (P.θ/4) P.γ f) (hcap : P.cap b α G s c p.length)
    (hL : 4*(p.length:ℝ) ≤ (2:ℝ)^P.levels) :
    Reliable (P.askSlots B r G b A α) p b A (baseRadius b α) (fraction P.γ)
      (fun I => P.multiplier r b A α * (P.factor*P.fee b α c f I)) (P.nodeRisk r b A α) := by
  have hγ : P.γ ≤ 1 := h.small.trans
    (threshold_bounds hw.pos hw.small (hw.radius.trans hw.bound) b).2
  have hf : fraction P.γ ≤ 1 := by unfold fraction; nlinarith [P.pos]
  refine ⟨hw.radius.trans hw.bound,hf,h.nodeRisk_nonneg r,?_⟩
  intro I X Y hX hY
  have hn := And.intro hX.inhabited hY.inhabited
  let x := X.min' hn.1
  let y := Y.min' hn.2
  have hx := hX.close x (X.min'_mem _)
  have hy := hY.close y (Y.min'_mem _)
  obtain ⟨hq,hb,hnear⟩ := hw.base (I.lt.le.trans I.bound) hx hy
    (show α ≤ 2*α by linarith [hw.pos])
  let T := P.fee b α c f I
  let D := (3/4:ℝ)^r
  let U := 10*r*T
  let a := (A:ℝ)^2*tailCalls A (baseRadius b α)
  let d := surveyCalls b A P.draws
  let q := searches A (quickRadius b α)
  have hT : 0 ≤ T := P.fee_nonneg _ _ _ _ _
  have hU : 0 ≤ U := by unfold U; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (tailCalls_nonneg _ _)
  have hd : 0 ≤ d := surveyCalls_nonneg _ _ _
  have hq' : 0 ≤ q := searches_nonneg _ _
  have hrisk := h.nonneg
  have hfactor : 1 ≤ P.factor := by
    unfold Settings.factor
    linarith [Nat.cast_nonneg (α := ℝ) P.draws,Nat.cast_nonneg (α := ℝ) P.levels]
  have hF : 0 ≤ P.factor := by linarith
  have hquick : quickRadius b α ≤ baseRadius b α := by unfold quickRadius baseRadius; omega
  have hs := hB.scan_spec (R := quickRadius b α) (x := x) (fits := fun _ => True)
    r A (fun v hv _ => Settings.region (I := I) c hp hx (hv.mono hquick))
  rw [explore_complete G A (fun _ => True) x (quickRadius b α) hq (by simp)] at hs
  have hfee : 10*r*Real.sqrt (OnePin.normSq (weight c) (f I)) ≤ U :=
    mul_le_mul_of_nonneg_left (h.mass_fee c f I) (by positivity)
  have hs' := hs.weaken (fun _ q => q) (mul_le_mul_of_nonneg_left hfee hq') le_rfl
  have hcost : q*U + (a*U + (P.factor*T + d*U)) ≤ P.multiplier r b A α * (P.factor*T) := by
    change _ ≤ (1+(q+(a+d))*(10*r))*(P.factor*T)
    have he := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (q+(a+d))*U by positivity)
    unfold U at he ⊢
    linarith
  have herr : q*D + (a*D + (P.risk + d*D)) ≤ P.nodeRisk r b A α := by
    change _ ≤ P.risk + (q+(a+d))*D
    linarith
  simp only [Settings.askSlots,nodeSlots,dite_eq_left hn]
  refine Meets.weaken ?_ (fun _ h => h) hcost herr
  apply hs'.seq (by positivity)
  rintro S rfl
  dsimp only
  by_cases hm : y ∈ vertices G x (quickRadius b α)
  · rw [ite_eq_left hm]
    have hg := queryGrid_spec (I := I) (b := b) (η := fraction P.γ)
      (R := baseRadius b α) (T := tailCalls A (baseRadius b α)*U)
      (δ := tailCalls A (baseRadius b α)*D)
      (tail := fun u => findTail B r A u (baseRadius b α))
      (mul_nonneg (tailCalls_nonneg _ _) hU) (mul_nonneg (tailCalls_nonneg _ _) hD)
      hX.size hY.size (by
        intro u hu v hv
        have hclose := hX.close u hu
        have hv' := hnear ((mem_vertices _ _ _ _).mp hm) u v hclose (hY.close v hv)
        exact (hB.tail_spec r (fun _ h => Settings.region (I := I) c hp hclose h)
          (hb _ hclose) hv').weaken (fun _ h => h)
            (mul_le_mul_of_nonneg_left hfee (tailCalls_nonneg _ _)) le_rfl)
    apply (hg.send (g := Sum.inl) (R := GoodReply p b A (baseRadius b α)
      (fraction P.γ) I X Y) (fun _ hf => hf)).weaken (fun _ h => h)
    · rw [← mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · rw [← mul_assoc]
      exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right hm]
    have hwin := hw.window I.lt.le I.bound hx hy (fun h => hm ((mem_vertices _ _ _ _).mpr h))
    have hsrv := hwin.serveSlots (I := I) h hc hB r hp hcap hL
    apply (hsrv.send (g := Sum.inr) (R := GoodReply p b A (baseRadius b α)
      (fraction P.γ) I X Y) (fun _ hf => hf)).weaken (fun _ h => h)
    · exact le_add_of_nonneg_left (mul_nonneg ha hU)
    · exact le_add_of_nonneg_left (mul_nonneg ha hD)

end PathPrinting.Balls
