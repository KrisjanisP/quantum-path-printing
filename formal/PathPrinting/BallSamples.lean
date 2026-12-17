module

public import PathPrinting.BallTrials
public import PathPrinting.RowRisk

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Paid
variable {A : Type}

/-- Issue the requests in order. Only the finite vector of replies
is passed to the next phase. -/
def collect : (n : ℕ) → (Fin n → Paid A) → Paid (Fin n → A)
  | 0, _ => ret (fun i => Fin.elim0 i)
  | n+1, p => (p 0).seq fun a =>
      (collect n (fun i => p i.succ)).send (fun v => Fin.cons a v)

theorem collect_meets {τ δ : ℝ} (hd : 0 ≤ δ)
    {n : ℕ} (p : Fin n → Paid A) (P : Fin n → A → Prop)
    (h : ∀ i, Meets (p i) (P i) τ δ) :
    Meets (collect n p) (fun v => ∀ i, P i (v i)) (n*τ) (n*δ) := by
  induction n with
  | zero =>
    exact ret_meets (fun i => Fin.elim0 i) (by simp) (by simp)
  | succ n ih =>
    have htail := ih (fun i => p i.succ) (fun i => P i.succ) (fun i => h _)
    rw [collect,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      add_comm _ τ,add_comm _ δ]
    apply (h 0).seq (by positivity)
    intro a ha
    apply htail.send
    intro v hv i
    cases i using Fin.cases with
    | zero => simpa
    | succ i => simpa using hv i

end Paid

namespace Balls
open GraphFlow SimpleGraph Slots MeasureTheory Confidence
open scoped GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A i j n : ℕ} {α γ H δ : ℝ}

def Covers (p : G.Walk s t) (b i j : ℕ) (d : Fin n → Option G.edgeSet) :=
  ∃ l, d l ∈ some '' (↑(middleEdges p b i j) : Set G.edgeSet)

theorem Window.samples [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)]
    (L : Layout V Bool G.edgeSet D) (hor : IsOrientation G L.G)
    (W : Window p b A α i j (L.pin true) (L.pin false))
    (S : Scale γ ((j-i : ℕ):ℝ) H) (hu : γ ≤ threshold b A α)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ γ^2/10000)
    (hδ : 0 < δ) (hn : trialCount γ δ ≤ n) (cost : ℕ) :
    Paid.Meets (chargedRow (L.edgeDraw J a hJ H).toMeasure n cost)
      (Covers p b i j) ((n:ℝ)*cost) δ := by
  have hd := W.draw L hor S hu J a hJ hv hc herr
  have hg := S.pos
  have hmiss := miss_set (L.edgeDraw J a hJ H).toMeasure _
    (Set.toFinite _).measurableSet n hd
  apply chargedRow_meets
  refine (measureReal_mono ?_).trans (hmiss.trans
    (decay (by positivity) (by nlinarith [S.small]) hδ hn))
  intro ω hω k hk he
  exact hω ⟨⟨k,hk⟩,he⟩

end Balls
end PathPrinting
