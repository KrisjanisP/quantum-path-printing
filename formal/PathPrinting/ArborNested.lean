module

public import PathPrinting.ArborSocket
public import PathPrinting.ArborScan

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Forest.Arbor

open Dialogue

variable {Ω I : Type} {q : Menu Ω} [DecidableEq I]

private theorem post_bind {X Y Z : Type} (t : Dialogue q X)
    (k : X → Dialogue q Y) (f : Y → Z) :
    (t.bind k).post f = t.bind (fun x => (k x).post f) := by
  induction t with
  | stop x => rfl
  | ask i next ih => simp only [Dialogue.post, Dialogue.bind] at ih ⊢; simp only [ih]

private theorem post_post {X Y Z : Type} (t : Dialogue q X) (f : X → Y) (g : Y → Z) :
    (t.post f).post g = t.post (fun x => g (f x)) := by
  change (t.bind (fun x => .stop (f x))).post g = _
  rw [post_bind]
  rfl

private theorem post_id {X : Type} (t : Dialogue q X) : t.post id = t := by
  induction t with
  | stop x => rfl
  | ask i next ih => simp only [Dialogue.post, Dialogue.bind] at ih ⊢; simp only [ih]

private def accum (D : Finset I) (a : ℕ) (r : Finset I × ℕ) : Finset I × ℕ :=
  (D ∪ r.1, a + r.2)

private theorem overloaded_post_cons (ask : I → Dialogue q (ℕ × ℕ))
    (b : ℕ) (j : I) (l : List I) (D : Finset I) (a : ℕ) :
    (overloaded ask b (j :: l)).post (accum D a) = (ask j).bind (fun x =>
      (overloaded ask b l).post
        (accum (if b < x.1 then insert j D else D) (a + x.2))) := by
  rw [overloaded, post_bind]
  congr 1
  funext x
  rw [post_post]
  apply congrArg ((overloaded ask b l).post)
  funext r
  by_cases hx : b < x.1 <;> simp [hx, accum, Finset.union_insert, Finset.insert_union,
    Nat.add_assoc]

/-- Share one suffix pool across all accumulated sets and counts. Each list
position adds at most one copy of its input pool per accumulator value. -/
theorem overloaded_size [Fintype I] {F : ∀ i, Finset (q.Answer i)}
    {ask : I → Dialogue q (ℕ × ℕ)} {B M : ℕ} {S : Finset (ℕ × ℕ)}
    (hb : ∀ j, FitsSize F (ask j) B) (hmax : ∀ j, LeavesIn S (ask j))
    (hM : ∀ x ∈ S, x.2 ≤ M) (b : ℕ) (l : List I) :
    FitsSize F (overloaded ask b l) (Fintype.card (Finset I) * (l.length*M+1) *
      (1 + l.length*B)) := by
  let limit := l.length * M
  let E := Finset I × Fin (limit+1)
  let K := Fintype.card (Finset I) * (limit+1)
  have hE : Fintype.card E = K := by simp only [E, K, Fintype.card_prod, Fintype.card_fin]
  have go (s : List I) : ∃ U : Finset (Dialogue q (Finset I × ℕ)),
      U.card ≤ K * (1 + s.length*B) ∧ ∀ (D : Finset I) (a : ℕ),
        a + s.length*M ≤ limit →
        FitsPool F U ((overloaded ask b s).post (accum D a)) := by
    induction s with
    | nil =>
      let terminal : E → Dialogue q (Finset I × ℕ) := fun z => .stop (z.1, z.2.val)
      refine ⟨Finset.univ.image terminal, ?_, ?_⟩
      · simpa only [Finset.card_univ, hE, List.length_nil, Nat.zero_mul, Nat.add_zero,
          Nat.mul_one] using Finset.card_image_le (s := Finset.univ) (f := terminal)
      · intro D a ha
        have ha' : a < limit+1 := by simpa using Nat.lt_succ_of_le ha
        simpa [FitsPool, overloaded, Dialogue.post, Dialogue.bind, accum] using
          (Finset.mem_image.mpr ⟨(D, ⟨a, ha'⟩), Finset.mem_univ _, rfl⟩ :
            Dialogue.stop (D, a) ∈ Finset.univ.image terminal)
    | cons j s ih =>
      obtain ⟨U, hU, hu⟩ := ih
      obtain ⟨V, hV, ht⟩ := hb j
      let next (D : Finset I) (a : ℕ) (x : ℕ × ℕ) :=
        (overloaded ask b s).post (accum (if b < x.1 then insert j D else D) (a + x.2))
      let part (z : E) := V.image (fun u => u.bind (next z.1 z.2.val))
      let C := Finset.univ.biUnion part
      have hC : C.card ≤ K * B := by
        simpa only [C, Finset.card_univ, hE] using
          Finset.card_biUnion_le_card_mul Finset.univ part B
            (fun _ _ => Finset.card_image_le.trans hV)
      refine ⟨C ∪ U, ?_, ?_⟩
      · calc
          _ ≤ K*B + K*(1 + s.length*B) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add hC hU)
          _ = K*(1 + (j :: s).length*B) := by
            rw [← Nat.mul_add, List.length_cons, Nat.succ_mul]
            congr 1
            omega
      · intro D a ha
        have hroom : a + M + s.length*M ≤ limit := by
          rw [List.length_cons, Nat.succ_mul] at ha
          omega
        have ha' : a < limit+1 := by omega
        have hnext (x : ℕ × ℕ) (hx : x ∈ S) : FitsPool F U (next D a x) :=
          hu _ _ (by have := hM x hx; omega)
        rw [overloaded_post_cons]
        apply (ht.bind_of_leaves (hmax j) hnext).mono
        refine Finset.union_subset ?_ Finset.subset_union_right
        intro t ht'
        exact Finset.mem_union_left U
          (Finset.mem_biUnion.mpr ⟨(D, ⟨a, ha'⟩), Finset.mem_univ _, ht'⟩)
  obtain ⟨U, hU, hu⟩ := go l
  refine ⟨U, hU, ?_⟩
  have he : accum (∅ : Finset I) 0 = id := by
    funext r
    simp [accum]
  simpa only [he, post_id] using hu ∅ 0 (by simp [limit])

end PathPrinting.Forest.Arbor
