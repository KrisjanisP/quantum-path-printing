module

public import PathPrinting.ArborCountPlug

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Search Terminal

set_option autoImplicit false

theorem sampleToken_le {u n : ℕ} (hu : 20 ≤ u) (hn : n ≤ sampleBound u) :
    n+1 ≤ 2^(10*u) := by
  have h := (ballot_room hu hn).1
  have one : Room (2^u) 1 0 := ⟨h.base,by simp⟩
  exact ((h.add one).relax (e := 10) (by decide)).bits

private theorem linearToken_le {u n : ℕ} (hu : 20 ≤ u) (hn : n ≤ 100*u) :
    n ≤ 2^(10*u) := by
  have hp : 100*u ≤ sampleBound u := by
    rw [sampleBound,pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (Nat.le_succ n).trans (sampleToken_le hu (hn.trans hp))

variable {V : Type} [Fintype V] {a : ℕ}

theorem siteWindow (b : Setup V) (c : V → ℕ) (s : Site V a) (P : Sym2 V → Bool)
    (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (hu : SizeOK V s.T) :
    (spec b c s P).ScanWindow (1/(Fintype.card V:ℝ)^(a+128)) (names V) (tags V a)
      (Nat.clog 2 (Fintype.card V)) := by
  have hv : 2 ≤ Fintype.card V := le_trans (by omega) (clog_le_size _)
  exact device_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) s.T a hu.1 hv ha
    (gauge b c s.T s.z) rfl s.i ⊤ s.x P

theorem siteCaps (Q : Search (⊤ : SimpleGraph V))
    (h : Q.ScanWindow (1/(Fintype.card V:ℝ)^(a+128)) (names V) (tags V a)
      (Nat.clog 2 (Fintype.card V))) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    let N := Fintype.card V
    let l := Nat.clog 2 N
    let z := 2^(10*l)
    let q := N^(a+128)
    Q.K+2 ≤ z ∧ Q.b+3 ≤ z ∧ rounds V ≤ z ∧ names V ≤ 10*l ∧ tags V a ≤ z ∧
      edgeCount N Q.K Q.b q+1 ≤ z ∧ freshCount N Q.K Q.b q ≤ z ∧
      labelCount 1 Q.K (names V) q+1 ≤ z ∧ tagCount (tags V a) Q.K (names V) q+1 ≤ z := by
  intro N l z q
  have hu : 20 ≤ l := h.large
  have hn : 2 ≤ N := le_trans (show 2 ≤ l by omega) (clog_le_size N)
  have hb : Q.b ≤ 20*l := h.levels
  have hc : Q.K ≤ 30*l := h.clocks
  have hd : rounds V ≤ 14*l := h.splits
  have cap (m : ℕ) (hm : m ≤ sampleBound l) : m ≤ z :=
    (Nat.le_succ m).trans (sampleToken_le hu hm)
  have poly {m x : ℕ} (hm : m ≤ 10^13) (hx : x ≤ m*l^2) : x ≤ sampleBound l :=
    hx.trans (Nat.mul_le_mul_right _ hm)
  have hlabel := (Q.repetitions hn ha h.rank h.positions h.levels h.clocks h.splits).2.2
  have he := edge_count Q (a+128)
  have hf := fresh_count Q (a+128)
  have hl := label_count Q Unit (names V) N (a+128)
  rw [Fintype.card_unit] at hl
  have ht := tag_count Q (tags V a) (names V) N (a+128)
  exact ⟨linearToken_le hu (by omega),linearToken_le hu (by omega),linearToken_le hu (by omega),
    h.rank,cap _ (poly (by decide : 10^8 ≤ 10^13) h.positions),
    sampleToken_le hu (he.le.trans h.trials),cap _ (poly (by decide : 10000 ≤ 10^13) (hf.le.trans h.draws)),
    sampleToken_le hu (hl.le.trans hlabel.1),sampleToken_le hu (ht.le.trans hlabel.2)⟩

theorem terminalCaps (b : Setup V) (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    let N := Fintype.card V
    let l := Nat.clog 2 N
    let z := 2^(10*l)
    terminalIndex N+1 ≤ z ∧ Terminal.scaleCap N+1 ≤ z ∧
      terminalCount (Terminal.scaleCap N+1) (terminalIndex N) (N^a)+1 ≤ z ∧
      terminalCount 1 (terminalIndex N) (N^(a+2))+1 ≤ z := by
  intro N l z
  have hal : a+20 ≤ l := ha
  have hu : 20 ≤ l := by omega
  have hn : 2 ≤ N := le_trans (show 2 ≤ l by omega) (clog_le_size N)
  obtain ⟨_,_,_,_,_,hs,hJ,_⟩ :=
    scheme_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) 0 a (Nat.zero_le _) ha
  change Terminal.scaleCap N ≤ 2*l at hs
  change terminalIndex N ≤ 4*l at hJ
  have hS : Fintype.card (Fin (Terminal.scaleCap N+1)) ≤ l^2 := by
    rw [Fintype.card_fin,pow_two]
    exact (show Terminal.scaleCap N+1 ≤ 3*l by omega).trans
      (Nat.mul_le_mul_right l (show 3 ≤ l by omega))
  have hR : Fintype.card (Fin 1) ≤ l^2 := by
    rw [Fintype.card_fin]
    exact Nat.one_le_pow _ _ (by omega)
  have hsamp : terminalCount (Terminal.scaleCap N+1) (terminalIndex N) (N^a) ≤ sampleBound l := by
    rw [← Fintype.card_fin (Terminal.scaleCap N+1),terminal_count]
    exact probe_trials hn ha hS hJ
  have hr : terminalCount 1 (terminalIndex N) (N^(a+2)) ≤ sampleBound l := by
    rw [← Fintype.card_fin 1,terminal_count]
    exact probe_trials_window hn (by omega : a+2 ≤ l+128) hu hR hJ
  exact ⟨linearToken_le hu (by omega),linearToken_le hu (by omega),
    sampleToken_le hu hsamp,sampleToken_le hu hr⟩

end PathPrinting.Forest.Arbor
