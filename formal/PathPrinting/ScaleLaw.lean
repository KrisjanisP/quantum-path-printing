module

public import PathPrinting.MeterWindow
public import PathPrinting.OuterLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk CutPlan Terminal
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

def atScale (p : G.Walk s t) (T a : ℕ) (c : V → ℕ)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) : Paid (List V) :=
  let n := Fintype.card V
  let Q := scheme p T (a+3)
  let Ω := Q.CutTape × DirectionTape n (a+3)
  (controller p T a c f).word (fun u : Ω => seeds e u.1) (fun u => seeds g u.2)
    (attempts n a) T (a+3) n (2*n^2) (1/(n:ℝ)^a)

theorem controller_covered (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath)
    (T a : ℕ) (ht : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    (controller p T a c f).Covered T (a+3) := by
  have ha' : a+3+17 ≤ Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨hv,hm,_⟩ := scheme_spec hG p hp T (a+3) hl hu ha'
  refine ⟨hv,hm,hc,hports,hw,Nat.succ_pos _,?_,?_⟩
  · have hn := (Nat.zero_le _).trans_lt hp.length_lt
    change 0 < 1/(Fintype.card V:ℝ)^(a+128)
    positivity
  · intro σ τ hr hs htag R hR C write b m out ts h
    exact run_allowance p hp T (a+3) ht hu ha' hc hw hv hR hr hs hm htag h

theorem controller_good {A : Type} [Fintype A] [Nonempty A]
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
    Paid.Meets ((controller p T a c f).word cut tag (attempts n a) T (a+3) n (2*n^2) δ)
      (· = p.support)
      ((probeRate n + sweepRate n)*Real.sqrt ((p.length:ℝ)*volume G s c)) (δ+(δ+δ)) := by
  intro n δ
  let k := attempts n a
  have hn : 2 ≤ n := by
    have hd : 1 ≤ p.length := by cases p <;> simp_all
    exact hd.trans_lt hp.length_lt
  have hK := hu.trans (Nat.mul_le_mul_left 8 hp.length_lt.le)
  have hM : volume G s c ≤ 2*n^2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (zone G s))).trans hw
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : 0 < k := Nat.mul_pos (Nat.succ_pos _) (by unfold n; omega)
  let _ : NeZero k := ⟨hk.ne'⟩
  have h := controller_covered hG p hp T a ht hl hu ha c hc hports hw f
  have hg := h.word cut tag (k := k) hne ht hl hK hM hδ hword
  obtain ⟨_,hs,hr⟩ := controller_window p T a c f hn ha hK
  obtain ⟨_,_,_,hk',_,_,hj,_⟩ := scheme_window p T a hK ha
  have hm := probe_trials hn ha (I := Fin k) (by rwa [Fintype.card_fin]) hj
  have hx : (T:ℝ)*volume G s c ≤ 9*((p.length:ℝ)*volume G s c) := by
    rw [← mul_assoc]
    have ht' : T ≤ 9*p.length := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht') (Nat.cast_nonneg _)
  rw [add_mul]
  apply hg.weaken
  · exact fun _ hz => hz
  · exact add_le_add (probe_price hk' hm hx) hs
  · exact add_le_add le_rfl (add_le_add le_rfl hr)

theorem atScale_good (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (hne : s ≠ t)
    (T a : ℕ) (ht : 0 < T) (hl : p.length ≤ T) (hu : T ≤ 8*p.length)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hports : ∀ v, ports G v ≤ c v)
    (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V)))
    (e : CutPacking (Fintype.card V)) (g : TagPacking (Fintype.card V)) :
    let n := Fintype.card V
    let δ := 1/(n:ℝ)^a
    Paid.Meets (atScale p T a c f e g) (· = p.support)
      ((probeRate n + sweepRate n)*Real.sqrt ((p.length:ℝ)*volume G s c)) (δ+(δ+δ)) := by
  intro n δ
  simp only [atScale]
  apply controller_good hG p hp hne T a ht hl hu ha c hc hports hw f
  exact rehearse_for hG p hp T a ht hl hu ha c hc hw f e g

end PathPrinting.Forest
