module

public import PathPrinting.TagEvents
public import PathPrinting.TagQueries
public import PathPrinting.EncodeSound

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Direction

open Hash
variable {r L : ℕ} (T : Direction r)

lemma try_isolated (s : Seed r) (j : Fin (r+1)) (U D : ℕ) (R : Replies)
    (hm : T.Matches s j R) (i : Fin L) (x : Bits r)
    (hx : T.Isolated s j (T.key s j x).val x)
    (hmin : ∀ y ∈ T.F, (T.key s j x).val ≤ (T.key s j y).val)
    (ha : (T.key s j x).val*D^2 ≤ 16*1024^2*U^2) :
    tryCode j U D R i = some ⟨i,j,(T.key s j x).val⟩ := by
  have h1 := label_exists _ _ _ hm.first x hx.1 hmin
  have h2 := label_exists _ _ _ (hm.read _ (T.key s j x).isLt) x hx.2.1
    (fun y hy => by rw [hx.2.2 y hy])
  have h3 := (hm.exceptAt _ (T.key s j x).isLt _ (T.rank x).isLt).1.mpr (by
    rintro ⟨y,hy,hne⟩
    exact hne (by rw [hx.2.2 y hy]))
  simp only [tryCode,h1,Option.bind_some,ite_eq_left ha,h2,h3,ite_true]

theorem skip (hv : T.Valid) (σ : Fin L → Seed r) (h : T.Covered σ)
    (d U D : ℕ) (hd : T.Estimates d U D)
    (R : Fin L → Replies) (hm : ∀ i, T.Matches (σ i) (widthExp r (64*U)) (R i))
    (he : encode (widthExp r (64*U)) U D R = none) :
    T.forward * T.volume < d^2 := by
  by_contra! hvol
  have hf : 0 < T.forward :=
    Nat.pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos hd.pos _) hvol)
  let j := widthExp r (64*U)
  obtain ⟨i,hi⟩ := T.lucky_of_covered hv h hd hf
  obtain ⟨x,hx,hmin,hlt⟩ := T.lucky_key hv (σ i) j hi
  have hk := grid_index_lt T.forward T.low (2^j.val) _ U r hf (by positivity) hlt
    (T.low_spec hv hf).2 (T.chosen_spec hv hd).2
  have ha := bucket_accepted _ _ _ _ _ _ hf hk hvol hd.lower hd.close
  have hs := T.try_isolated (σ i) j U D (R i) (hm i) i x hx hmin ha
  have hn := List.findSome?_eq_none_iff.mp he i (by simp)
  exact Option.some_ne_none _ (hs.symm.trans hn)

/-- Quantify over all calibrated estimates and all correct label replies
after fixing the tape. A fresh correct parent lookup can be used to decode. -/
def Works (σ : Fin L → Seed r) : Prop :=
  ∀ d U D, T.Estimates d U D →
    let j := widthExp r (64*U)
    ∀ R : Fin L → Replies, (∀ i, T.Matches (σ i) j (R i)) →
      match encode j U D R with
      | none => T.forward * T.volume < d^2
      | some c => T.Certified σ j d U D c

theorem works (hv : T.Valid) (σ : Fin L → Seed r) (h : T.Covered σ) : T.Works σ := by
  intro d U D hd j R hm
  cases he : encode j U D R with
  | none => exact T.skip hv σ h d U D hd R hm he
  | some c => exact T.encode_sound hv σ j d U D hd R hm c he

end PathPrinting.Forest.Direction
