module

public import PathPrinting.Bisect

@[expose] public section
noncomputable section

namespace PathPrinting.Forest
open SimpleGraph

theorem bisect_local {V : Type*} (P : Sym2 V → Bool) (hit : V → V → Bool)
    (split : V → V → Option (V × V)) (k : ℕ) (x y : V) :
    ∃ s t : Finset (V × V), s.card ≤ 2*k ∧ t.card ≤ k ∧
      ∀ (hit' : V → V → Bool) (split' : V → V → Option (V × V)),
        (∀ a b, (a,b) ∈ s → hit' a b = hit a b) →
        (∀ a b, (a,b) ∈ t → split' a b = split a b) →
        bisect P hit' (fun _ => split') k x y =
          bisect P hit (fun _ => split) k x y := by
  classical
  induction k generalizing x y with
  | zero =>
    exact ⟨∅, ∅, by simp, by simp, by intros; rfl⟩
  | succ k ih =>
    have hbase : ∀ (a b c : V),
        ∃ s t : Finset (V × V), s.card ≤ 2*(k+1) ∧ t.card ≤ k+1 ∧
          ∀ hit' split', (∀ a b, (a,b) ∈ s → hit' a b = hit a b) →
            (∀ a b, (a,b) ∈ t → split' a b = split a b) →
            hit' x y = hit x y ∧ hit' x c = hit x c ∧
            split' x y = split x y ∧
            bisect P hit' (fun _ => split') k a b =
              bisect P hit (fun _ => split) k a b := by
      intro a b c
      obtain ⟨s,t,hs,ht,hrec⟩ := ih a b
      refine ⟨insert (x,y) (insert (x,c) s), insert (x,y) t, ?_, ?_, ?_⟩
      · have h1 := Finset.card_insert_le (x,y) (insert (x,c) s)
        have h2 := Finset.card_insert_le (x,c) s
        omega
      · have h1 := Finset.card_insert_le (x,y) t
        omega
      · intro hit' split' hh hz
        refine ⟨hh x y (by simp), hh x c (by simp), hz x y (by simp), ?_⟩
        apply hrec hit' split'
        · intro c d hcd
          exact hh c d (by simp [hcd])
        · intro c d hcd
          exact hz c d (by simp [hcd])
    cases hxy : hit x y with
    | false =>
      refine ⟨{(x,y)}, ∅, by simp; omega, by simp, ?_⟩
      intro hit' split' hh _
      have hh' := hh x y (by simp)
      simp [bisect, drive, hxy, hh']
    | true =>
      cases hsp : split x y with
      | none =>
        refine ⟨{(x,y)}, {(x,y)}, by simp; omega, by simp, ?_⟩
        intro hit' split' hh hz
        have hh' := hh x y (by simp)
        have hz' := hz x y (by simp)
        simp [bisect, drive, hxy, hsp, hh', hz']
      | some pair =>
        obtain ⟨u,v⟩ := pair
        cases hxu : hit x u with
        | true =>
          obtain ⟨s,t,hs,ht,h⟩ := hbase x u u
          refine ⟨s,t,hs,ht,?_⟩
          intro hit' split' hh hz
          obtain ⟨ha,hb,hc,hd⟩ := h hit' split' hh hz
          simp only [bisect] at hd
          simp [bisect, drive, hxy, hsp, hxu, ha, hc, hb, hd]
        | false =>
          cases he : P s(u,v) with
          | true =>
            obtain ⟨s,t,hs,ht,h⟩ := hbase x u u
            refine ⟨s,t,hs,ht,?_⟩
            intro hit' split' hh hz
            obtain ⟨ha,hb,hc,_⟩ := h hit' split' hh hz
            simp [bisect, drive, hxy, hsp, hxu, he, ha, hc, hb]
          | false =>
            obtain ⟨s,t,hs,ht,h⟩ := hbase v y u
            refine ⟨s,t,hs,ht,?_⟩
            intro hit' split' hh hz
            obtain ⟨ha,hb,hc,hd⟩ := h hit' split' hh hz
            simp only [bisect] at hd
            simp [bisect, drive, hxy, hsp, hxu, he, ha, hc, hb, hd]

end PathPrinting.Forest
