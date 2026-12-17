module

public import PathPrinting.BandRatio
public import PathPrinting.BatchBalance
public import PathPrinting.ExceptionalSet

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence Schedule Balls Paid Forest
open scoped GraphFlow

variable {V : Type} [Fintype V]

def margin (q γ : ℝ) := q/1024*γ^2/64

def Balanced {D : SimpleGraph V} {x y : V} (p : D.Walk x y) (ρ : ℝ) (k : ℕ) :=
  k < p.length ∧ ρ*p.length ≤ (k+1:ℕ) ∧ ρ*p.length ≤ (p.length-k:ℕ)

def screening (P : Settings) (c : V → ℕ) (H : ℕ) (i : Fin (P.clocks+1))
    (D : SimpleGraph V) (x y u v : V) (ρ : ℝ) : Paid Bool := by
  classical
  exact (P.shared c H i D x v).seq fun a =>
    (P.shared c H i D u y).send fun b =>
      decide (2*ρ ≤ min (decodeR H a / H) (decodeR H b / H))

variable {G D : SimpleGraph V} {x y u v : V} {c : V → ℕ}
  {L H : ℕ} {P : Settings} {i : Fin (P.clocks+1)} {T q γ : ℝ} {k : ℕ}

theorem Tuned.screening_cost (h : Tuned G x y c L P i T) (hd : D ≤ G)
    (hh : 1 ≤ H) (_hl : H ≤ L) (u v : V) (ρ : ℝ) :
    Meets (screening P c H i D x y u v ρ) (fun _ => True) (2*T) (2*P.η) := by
  have hone (a b : V) : Meets (P.shared c H i D a b) (fun _ => True) T P.η := by
    have hm := (pair D c a b H).estimateAt_spec i P.bits P.shots (Search.net_ok D)
      (h.capacity.valid hd _ _ hh) (weight_nonneg _) (by exact_mod_cast hh)
      h.precision.pos h.precision.bits h.precision.count h.precision.risk h.precision.log
    exact hm.weaken (fun _ _ => trivial) h.work le_rfl
  unfold screening
  rw [show 2*T = T+T by ring, show 2*P.η = P.η+P.η by ring]
  apply (hone x v).seq h.precision.risk.le
  intro a _
  exact (hone u y).send (fun _ _ => trivial)

theorem Tuned.screening (h : Tuned G x y c L P i T) (hd : D ≤ G)
    {p : D.Walk x y} (hp : p.length = D.dist x y) (hin : Inside G x L p)
    (hres : Locality.Resists p γ) (hq : 0 < q) (hg : 0 < γ) (hk : k < p.length)
    (hl : p.length ≤ H) (hu : (H:ℝ) ≤ 16*p.length/γ) (hL : H ≤ L)
    (he : 4*(5*P.θ) ≤ margin q γ) :
    Meets (screening P c H i D x y (p.getVert k) (p.getVert (k+1)) (margin q γ))
      (fun b => (Central p q k → b=true) ∧
        (b=true → Balanced p (margin q γ) k)) (2*T) (2*P.η) := by
  classical
  have hh : 1 ≤ H := by omega
  have hH : (0:ℝ) < H := by exact_mod_cast hh
  have ht : (p.take (k+1)).length = k+1 := by
    simp [Nat.min_eq_left (by omega : k+1 ≤ p.length)]
  have hd' : (p.drop k).length = p.length-k := by simp
  have hpath := p.isPath_of_length_eq_dist hp
  have distinct {a b : V} (w : D.Walk a b) (hw : w.IsPath) (hwpos : 0 < w.length) :
      a ≠ b := by
    intro e
    subst b
    exact hwpos.ne' (Walk.isPath_iff_nil.mp hw).length_eq_zero
  have hne₁ : x ≠ p.getVert (k+1) := by
    apply distinct (p.take (k+1)) (Walk.isPath_of_isSubwalk (p.isSubwalk_take (k+1)) hpath)
    rw [ht]; omega
  have hne₂ : p.getVert k ≠ y := by
    apply distinct (p.drop k) (Walk.isPath_of_isSubwalk (p.isSubwalk_drop k) hpath)
    rw [hd']; omega
  obtain ⟨l, hleft, hleftle⟩ := resistance_le_dist hne₁ (p.take (k+1)).reachable
  obtain ⟨r, hright, hrightle⟩ := resistance_le_dist hne₂ (p.drop k).reachable
  have hll : l ≤ (H:ℝ) := by
    apply hleftle.trans
    have hh' := D.dist_le (p.take (k+1))
    rw [ht] at hh'
    exact_mod_cast (hh'.trans (by omega : k+1 ≤ H))
  have hrr : r ≤ (H:ℝ) := by
    apply hrightle.trans
    have hh' := D.dist_le (p.drop k)
    rw [hd'] at hh'
    exact_mod_cast (hh'.trans (by omega : p.length-k ≤ H))
  have hx := hin x p.start_mem_support
  have hy := hin y p.end_mem_support
  have hv := hin _ (Walk.mem_support_iff_exists_getVert.mpr ⟨k+1,rfl,by omega⟩)
  have huw := hin _ (Walk.mem_support_iff_exists_getVert.mpr ⟨k,rfl,by omega⟩)
  unfold PathPrinting.Electrical.screening
  rw [show 2*T = T+T by ring, show 2*P.η = P.η+P.η by ring]
  apply (h.read hd hh hL hx hv).seq h.precision.risk.le
  intro a ha
  apply (h.read hd hh hL huw hy).send
  intro b hb
  have ha' := inverse_ratio hH hleft.1.le hll (ha.1 _ hleft)
  have hb' := inverse_ratio hH hright.1.le hrr (hb.1 _ hright)
  have hda : |decodeR H a / H - l/H| ≤ margin q γ := by
    have : decodeR H a / H = 1/(min 1 (max (1/2) a))-1 := by
      simp [decodeR, hH.ne']
    rw [this]
    exact ha'.trans he
  have hdb : |decodeR H b / H - r/H| ≤ margin q γ := by
    have : decodeR H b / H = 1/(min 1 (max (1/2) b))-1 := by
      simp [decodeR, hH.ne']
    rw [this]
    exact hb'.trans he
  have hmin : |min (decodeR H a / H) (decodeR H b / H) - min l r / H| ≤ margin q γ := by
    have ha'' := abs_le.mp hda
    have hb'' := abs_le.mp hdb
    have aux : |min (decodeR H a / H) (decodeR H b / H) - min (l/H) (r/H)| ≤ margin q γ := by
      apply abs_le.mpr
      constructor <;> (rcases le_total (decodeR H a / H) (decodeR H b / H) with h₁ | h₁) <;>
        (rcases le_total (l/H) (r/H) with h₂ | h₂) <;> simp [h₁, h₂] <;> linarith
    simpa only [min_div_div_right hH.le] using aux
  have hbala := balance p hp k hk hg hres (show 0 < q/1024 by positivity) rfl
    (by exact_mod_cast hl) hu hleft hright hmin
  constructor
  · intro hc
    have hs := (hbala.1 ⟨hc.2.1,hc.2.2⟩).2
    exact decide_eq_true hs
  · intro hs
    have hs' := of_decide_eq_true hs
    have hb' := hbala.2 hs'
    exact ⟨hk, hb'.2.2.trans hb'.1, hb'.2.2.trans hb'.2.1⟩

end PathPrinting.Electrical
