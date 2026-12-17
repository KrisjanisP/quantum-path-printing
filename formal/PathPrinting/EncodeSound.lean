module

public import PathPrinting.Direction

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Direction

variable {r L : ℕ} (T : Direction r)

theorem encode_sound (hv : T.Valid) (σ : Fin L → Hash.Seed r)
    (j : Fin (r+1)) (d U D : ℕ) (hd : T.Estimates d U D)
    (R : Fin L → Replies) (hm : ∀ i, T.Matches (σ i) j (R i))
    (c : Code r L) (he : encode j U D R = some c) :
    T.Certified σ j d U D c := by
  classical
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some he
  unfold tryCode at hi
  obtain ⟨k, hk, hi⟩ := Option.bind_eq_some_iff.mp hi
  split at hi
  next hacc =>
    obtain ⟨b, hb, hi⟩ := Option.bind_eq_some_iff.mp hi
    split at hi
    next hex =>
      have hc : (⟨i,j,k⟩ : Code r L) = c := Option.some.inj hi
      subst c
      obtain ⟨x, hx, hxk, _⟩ := (hm i).first.2 k hk
      have hklt : k < 2^r := hxk ▸ (T.key (σ i) j x).isLt
      obtain ⟨y, hy, hyb, _⟩ := (hm i).read k hklt |>.2 b hb
      have hblt : b < 2^r := hyb ▸ (T.rank y).isLt
      have hall : ∀ z, T.inBucket (σ i) j k z → (T.rank z).val = b := by
        intro z hz
        by_contra hn
        exact ((hm i).exceptAt k hklt b hblt).1.mp hex ⟨z, hz, hn⟩
      have hxBucket : T.inBucket (σ i) j k x := ⟨hv.subset hx, hxk⟩
      refine ⟨rfl, hklt, hacc, payload_step T.volume d k U D hd.sub hd.upper hd.child hacc,
        x, hx, hxBucket, ?_⟩
      intro z hz
      apply T.rank.injective
      apply Fin.ext
      exact (hall z hz).trans (hall x hxBucket).symm
    next => simp at hi
  next => simp at hi

end PathPrinting.Forest.Direction
