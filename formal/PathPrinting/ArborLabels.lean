module

public import PathPrinting.ArborCharge
public import PathPrinting.DirectionWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

open Dialogue Search Hash

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ) (u : Site V a)

private theorem labelOp_seats {I : Type} (D : I → Limit V → Focus V a)
    (i : (base b c u).LabelSlot I (names V)) : Seats (labelOp b c u D i) 3 := by
  have pin (d : Extra V a) (x : V) (g : TargetData V (names V))
      (j : Schedule.Index (base b c u).K) :
      Seats (issue (.pin u d x g j : Op b c a)) 3 := by
    have h : Seats (issue (.pin u d x g j : Op b c a)) (1+Fintype.card Bool) :=
      single (.pin u d x g j : Op b c a)
    simpa only [Fintype.card_bool] using h
  rcases i with ⟨z,t | ⟨j,l⟩⟩
  · exact pin .unchanged u.x (none,none) t
  · exact pin (D z l).trim (D z l).pin (D z l).test (j,true)

private theorem readPlan_seats {I A : Type} {v n : ℕ} (hv : 20 ≤ v)
    (hn : n ≤ sampleBound v) (D : I → Limit V → Focus V a)
    (t : (base b c u).RScan (names V) n I A)
    (ht : FitsSize (fun _ => ballotOutputs n) t (2^(100*v))) :
    Seats (readPlan b c u D t) (2^(120*v)) := by
  refine expand_bits (q := (base b c u).labelMenu I (names V) n)
    hv hn (fun _ => ballotOutputs n) t ht
    (fun i => (labelOp b c u D i).ballot n) ?_
    (fun _ => ballotOutputs_card n) ((base b c u).labelSlack (names V) n I)
  intro i X k
  exact ballot_cover (labelOp_seats b c u D i) n k

private theorem label_card (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) :
    2 ≤ Fintype.card V := by
  by_contra! h
  have hc := Nat.clog_mono_right 2 (show Fintype.card V ≤ 1 by omega)
  rw [Nat.clog_one_right] at hc
  omega

private theorem label_window (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (hu : SizeOK V u.T) :
    (base b c u).ScanWindow (1/(Fintype.card V:ℝ)^(a+128)) (names V) (tags V a)
      (Nat.clog 2 (Fintype.card V)) :=
  device_window (.nil : (⊥ : SimpleGraph V).Walk b.s b.s) u.T a hu.1
    (label_card ha) ha (gauge b c u.T u.z) rfl u.i ⊤ u.x (fun _ => false)

private theorem label_trials (ha : a+20 ≤ Nat.clog 2 (Fintype.card V))
    (w : (base b c u).ScanWindow (1/(Fintype.card V:ℝ)^(a+128)) (names V) (tags V a)
      (Nat.clog 2 (Fintype.card V))) :
    let n := Fintype.card V
    let l := Nat.clog 2 n
    labelCount 1 (base b c u).K (names V) (n^(a+128)) ≤ sampleBound l ∧
      tagCount (tags V a) (base b c u).K (names V) (n^(a+128)) ≤ sampleBound l := by
  dsimp only
  have h := (base b c u).repetitions (label_card ha) ha w.rank w.positions
    w.levels w.clocks w.splits
  have h₁ := label_count (base b c u) Unit (names V) (Fintype.card V) (a+128)
  rw [Fintype.card_unit] at h₁
  rw [h₁, tag_count (base b c u)]
  exact h.2.2

theorem lookup_seats (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (hu : SizeOK V u.T)
    (k : Label V a) :
    Seats (lookupOp b c u k) (2^(120*Nat.clog 2 (Fintype.card V))) := by
  have w := label_window b c u ha hu
  unfold lookupOp lookupWith
  apply readPlan_seats b c u w.large (label_trials b c u ha w).1
  exact ((base b c u).lookup_size _ _ _).mono w.label_width.1

theorem tag_seats (ha : a+20 ≤ Nat.clog 2 (Fintype.card V)) (hu : SizeOK V u.T)
    (x y : V) (U B : ℕ) :
    Seats (tagOp b c u x y U B) (2^(120*Nat.clog 2 (Fintype.card V))) := by
  have w := label_window b c u ha hu
  unfold tagOp tagWith
  apply readPlan_seats b c u w.large (label_trials b c u ha w).2
  exact ((base b c u).codeScan_size U B _ _ _).mono w.label_width.2

end PathPrinting.Forest.Arbor
