module

public import PathPrinting.LiveWord

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

def liveScale (p : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) : Paid (List V) :=
  let n := Fintype.card V
  let Q := scheme p T (a+3)
  let Ω := Q.CutTape × DirectionTape n (a+3)
  (controller p T a c f).online (fun u : Ω => seeds e u.1) (fun u => seeds g u.2)
    (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^(a+2))

theorem live_independent (p q : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    liveScale q T a c f e g = liveScale p T a c f e g := by
  let n := Fintype.card V
  let Q := scheme p T (a+3)
  let Ω := Q.CutTape × DirectionTape n (a+3)
  exact (controller p T a c f).reindex_online (fun u : Ω => seeds e u.1)
    (fun u => seeds g u.2) q (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^(a+2))

theorem single_roots {n k : ℕ} (a : ℕ) (hn : 2 ≤ n) (hk : k ≤ (Nat.clog 2 n)^2) :
    (k:ℝ)*(1/(n:ℝ)^(a+2)) ≤ 1/(n:ℝ)^a := by
  have hk' : (k:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast hk.trans (Nat.pow_le_pow_left (clog_le_size n) 2)
  rw [pow_add]
  field_simp
  exact hk'

theorem online_good {A : Type} [Fintype A] [Nonempty A]
    (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (T a : ℕ) (ht : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (cut : A → (scheme p T (a+3)).Seeds)
    (tag : A → Fin (SeedWalk.trials (Direction.confidence (Fintype.card V) (a+3))) →
      Seed (Direction.width (Fintype.card V)))
    (hword : retryFailure {u | (scheme p T (a+3)).Accepts (cut u) T}
      {u | (scheme p T (a+3)).Unsafe (cut u) f c (tag u)} (attempts (Fintype.card V) a) ≤
      1/(Fintype.card V:ℝ)^a) :
    let n := Fintype.card V
    let δ := 1/(n:ℝ)^a
    Paid.Meets ((controller p T a c f).online cut tag (attempts n a) T (a+3) n (2*n^2)
      (1/(n:ℝ)^(a+2))) (· = p.support)
      ((probeRate n + sweepRate n)*Real.sqrt ((p.length:ℝ)*volume G s c)) (δ+(δ+δ)) := by
  intro n δ
  have hn : 2 ≤ n := by
    have hd : 1 ≤ p.length := by cases p <;> simp_all
    exact hd.trans_lt hp.length_lt
  have hK := hu.trans (Nat.mul_le_mul_left 8 hp.length_lt.le)
  have hM : volume G s c ≤ 2*n^2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans hw
  have hδ : 0 < 1/(n:ℝ)^(a+2) := by positivity
  have h := controller_covered hG p hp T a ht hl hu ha c hc hports hw f
  have hg := h.online cut tag hne ht hl hK hM hδ hword
  obtain ⟨_,hs,hr⟩ := controller_window p T a c f hn ha hK
  obtain ⟨_,_,_,hk,_,_,hj,_⟩ := scheme_window p T a hK ha
  have hm := probe_trials_window (a := a+2) hn (by unfold n; omega) (by unfold n; omega)
    (I := Fin 1) (by rw [Fintype.card_fin]; unfold n; nlinarith) hj
  have hx : (T:ℝ)*volume G s c ≤ 9*((p.length:ℝ)*volume G s c) := by
    rw [← mul_assoc]
    have ht' : T ≤ 9*p.length := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht') (Nat.cast_nonneg _)
  rw [add_mul]
  apply hg.weaken
  · exact fun _ hz => hz
  · exact add_le_add (probe_price hk hm hx) hs
  · exact add_le_add le_rfl (add_le_add (single_roots a hn hk) hr)

theorem liveScale_good (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (T a : ℕ) (ht : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    let n := Fintype.card V
    let δ := 1/(n:ℝ)^a
    Paid.Meets (liveScale p T a c f e g) (· = p.support)
      ((probeRate n + sweepRate n)*Real.sqrt ((p.length:ℝ)*volume G s c)) (δ+(δ+δ)) := by
  intro n δ
  simp only [liveScale]
  apply online_good hG p hp hne T a ht hl hu ha c hc hports hw f
  exact rehearse_for hG p hp T a ht hl hu ha c hc hw f e g

end PathPrinting.Forest
