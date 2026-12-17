module

public import PathPrinting.ArborCharge

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

open Dialogue Terminal

private theorem probe_count_le (I : Type) [Fintype I] {N k : ℕ}
    (hu : 20 ≤ Nat.clog 2 N) (hk : k ≤ Nat.clog 2 N + 128)
    (hi : Fintype.card I ≤ (Nat.clog 2 N)^2)
    (hJ : terminalIndex N ≤ 4*Nat.clog 2 N) :
    terminalCount (Fintype.card I) (terminalIndex N) (N^k) ≤
      sampleBound (Nat.clog 2 N) := by
  rw [terminal_count]
  exact probe_trials_window (by have := clog_le_size N; omega) hk hu hi hJ

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ) {a : ℕ}

theorem scale_seats (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    Seats (scaleScanOp b c a) (2^(120*Nat.clog 2 (Fintype.card V))) := by
  let N := Fintype.card V
  let u := Nat.clog 2 N
  let J := terminalIndex N
  let n := terminalCount (scaleCap N+1) J (N^a)
  have hau : a+20 ≤ u := ha
  have hu : 20 ≤ u := by omega
  obtain ⟨_,_,_,_,_,hb,hJ,_⟩ :=
    scheme_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) 0 a (Nat.zero_le _) ha
  have hcard : Fintype.card (Scales N) ≤ u^2 := by
    simp only [Scales,Fintype.card_fin,pow_two]
    change scaleCap N ≤ 2*u at hb
    exact (show scaleCap N+1 ≤ 3*u by omega).trans
      (Nat.mul_le_mul_right u (show 3 ≤ u by omega))
  have hn : n ≤ sampleBound u := by
    simpa only [n,Scales,Fintype.card_fin] using
      probe_count_le (Scales N) hu (by omega : a ≤ u+128) hcard hJ
  let F : ∀ i, Finset ((menu (Scales N) J n).Answer i) := fun _ => ballotOutputs n
  have ht := (Terminal.scaleScan_size N J n F).mono (Terminal.probe_sizes hu hb hJ).2
  change Seats (scaleWith b c a n) (2^(120*u))
  refine expand_bits hu hn F _ ht
    (fun i : Scales N × Schedule.Index J => (issue (.scale i.1 i.2 : Op b c a)).ballot n)
    (fun i => ballot_cover ?_ n) (fun _ => ballotOutputs_card n) (probeSlack J n _)
  simpa only [Fintype.card_bool] using
    (show Seats (issue (.scale i.1 i.2 : Op b c a)) (1 + Fintype.card Bool) from single _)

theorem root_seats (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (T : ℕ) (z : Symbol V a) :
    Seats (rootScanOp b c T z) (2^(120*Nat.clog 2 (Fintype.card V))) := by
  let N := Fintype.card V
  let u := Nat.clog 2 N
  let J := terminalIndex N
  let n := terminalCount 1 J (N^(a+2))
  have hau : a+20 ≤ u := ha
  have hu : 20 ≤ u := by omega
  obtain ⟨_,_,_,_,_,hb,hJ,_⟩ :=
    scheme_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) 0 a (Nat.zero_le _) ha
  have hcard : Fintype.card (Fin 1) ≤ u^2 := by
    rw [Fintype.card_fin]
    exact Nat.one_le_pow _ _ (by omega)
  have hn : n ≤ sampleBound u := by
    simpa only [n,Fintype.card_fin] using
      probe_count_le (Fin 1) hu (by omega : a+2 ≤ u+128) hcard hJ
  let F : ∀ i, Finset ((menu (Fin 1) J n).Answer i) := fun _ => ballotOutputs n
  have ht := (Terminal.rootScan_size J n F).mono (Terminal.probe_sizes hu hb hJ).1
  have h := expand_bits hu hn F _ ht
    (fun i : Fin 1 × Schedule.Index J => (issue (.root T z i.2 : Op b c a)).ballot n)
    (fun i => ballot_cover (by
      simpa only [Fintype.card_bool] using
        (show Seats (issue (.root T z i.2 : Op b c a)) (1 + Fintype.card Bool) from single _)) n)
    (fun _ => ballotOutputs_card n) (probeSlack J n _)
  exact h.post (fun v => v 0)

end PathPrinting.Forest.Arbor
