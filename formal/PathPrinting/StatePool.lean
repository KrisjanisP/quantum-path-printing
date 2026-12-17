module

public import PathPrinting.DialoguePool
public import PathPrinting.TrimRecipe
public import PathPrinting.SingleLaw
public import PathPrinting.BillScan

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Recipe

variable {P : Pricing} {A : Type}

def Covered (W : Finset (Recipe P A)) : Recipe P A → Prop
  | .stop a => .stop a ∈ W
  | .reserve w t => .reserve w t ∈ W ∧ t.Covered W
  | .ask p w ok k => .ask p w ok k ∈ W ∧ ∀ x ∈ p.support, (k x).Covered W

def Stores (t : Recipe P A) (N : ℕ) := ∃ W, W.card ≤ N ∧ t.Covered W

theorem Stores.bits {t : Recipe P A} {d : ℕ} (h : t.Stores (2^d)) :
    ∃ W, t.Covered W ∧ Nonempty (↥W ↪ (Fin d → Bool)) := by
  obtain ⟨W, hc, hw⟩ := h
  refine ⟨W, hw, Function.Embedding.nonempty_of_card_le ?_⟩
  simpa using hc

end PathPrinting.Recipe

namespace PathPrinting.Dialogue

def timedSize (N m : ℕ) := (1 + N + N*(m+1))*(m+2)

variable {Ω A : Type} {q : Menu Ω} {P : Pricing}

private theorem pool_root {F : ∀ i, Finset (q.Answer i)} {U : Finset (Dialogue q A)}
    {t : Dialogue q A} (h : FitsPool F U t) : t ∈ U := by
  cases t with
  | stop => exact h
  | ask => exact h.1

private def basePool (U : Finset (Dialogue q A))
    (f : Dialogue q A → ℕ → Recipe P (Option A)) (m : ℕ) :=
  {Recipe.stop none} ∪
    U.image (fun t => match t with | .stop a => Recipe.stop (some a) | _ => Recipe.stop none) ∪
    (U ×ˢ Finset.range (m+1)).image (fun z => f z.1 z.2)

private def fullPool (U : Finset (Dialogue q A))
    (f : Dialogue q A → ℕ → Recipe P (Option A)) (m : ℕ) :=
  basePool U f m ∪
    (basePool U f m ×ˢ Finset.range (m+1)).image (fun z => Recipe.reserve z.2 z.1)

private theorem base_none (U : Finset (Dialogue q A)) (f : Dialogue q A → ℕ → Recipe P (Option A))
    (m : ℕ) : Recipe.stop none ∈ basePool U f m := by
  simp [basePool]

private theorem base_stop (U : Finset (Dialogue q A)) (f : Dialogue q A → ℕ → Recipe P (Option A))
    (m : ℕ) {a : A} (ha : Dialogue.stop a ∈ U) :
    Recipe.stop (some a) ∈ basePool U f m := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ha, rfl⟩))

private theorem base_node (U : Finset (Dialogue q A)) (f : Dialogue q A → ℕ → Recipe P (Option A))
    (m : ℕ) {t : Dialogue q A} {b : ℕ} (ht : t ∈ U) (hb : b ≤ m) :
    f t b ∈ basePool U f m := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(t,b), Finset.mem_product.mpr ⟨ht, Finset.mem_range.mpr (by omega)⟩, rfl⟩)

private theorem pool_reserve (U : Finset (Dialogue q A)) (f : Dialogue q A → ℕ → Recipe P (Option A))
    (m : ℕ) {z : Recipe P (Option A)} {w : ℕ} (hz : z ∈ basePool U f m) (hw : w ≤ m) :
    Recipe.reserve w z ∈ fullPool U f m := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(z,w), Finset.mem_product.mpr ⟨hz, Finset.mem_range.mpr (by omega)⟩, rfl⟩)

private theorem pool_card (U : Finset (Dialogue q A)) (f : Dialogue q A → ℕ → Recipe P (Option A))
    {N m : ℕ} (hu : U.card ≤ N) : (fullPool U f m).card ≤ timedSize N m := by
  have hb : (basePool U f m).card ≤ 1 + N + N*(m+1) := by
    calc
      _ ≤ ({Recipe.stop none} ∪ U.image (fun t => match t with
          | .stop a => Recipe.stop (some a) | _ => Recipe.stop none)).card +
          ((U ×ˢ Finset.range (m+1)).image (fun z => f z.1 z.2)).card := Finset.card_union_le _ _
      _ ≤ (1 + U.card) + U.card*(m+1) := by
        have h1 := Finset.card_union_le ({Recipe.stop none} : Finset (Recipe P (Option A)))
          (U.image (fun t => match t with | .stop a => Recipe.stop (some a) | _ => Recipe.stop none))
        have h3 := Finset.card_image_le (s := U ×ˢ Finset.range (m+1)) (f := fun z => f z.1 z.2)
        simp only [Finset.card_product, Finset.card_range] at h3
        simp only [Finset.card_singleton] at h1
        have h2' : (U.image (fun t => match t with | .stop a => (Recipe.stop (some a) : Recipe P (Option A)) | _ => Recipe.stop none)).card ≤ U.card := Finset.card_image_le
        omega
      _ ≤ 1 + N + N*(m+1) := by gcongr
  calc
    _ ≤ (basePool U f m).card +
        ((basePool U f m) ×ˢ Finset.range (m+1)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    _ = (basePool U f m).card * (m+2) := by simp [Finset.card_product]; ring
    _ ≤ timedSize N m := by unfold timedSize; exact Nat.mul_le_mul_right _ hb

theorem FitsSize.direct_stores {F : ∀ i, Finset (q.Answer i)} {t : Dialogue q A} {N : ℕ}
    (h : FitsSize F t N) (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, P (q.Answer i) (law i) (q.price i))
    (hf : ∀ i x, x ∈ (law i).support → x ∈ F i) (m : ℕ) (price : A → ℕ) :
    ((t.direct law ok price 0).trim m).Stores (timedSize N m) := by
  obtain ⟨U, hu, ht⟩ := h
  let f : Dialogue q A → ℕ → Recipe P (Option A) :=
    fun t b => (t.direct law ok price (m-b)).trim b
  let W := fullPool U f m
  have root {t : Dialogue q A} {b : ℕ} (ht : t ∈ U) (hb : b ≤ m) : f t b ∈ W :=
    Finset.mem_union_left _ (base_node U f m ht hb)
  have hnone : Recipe.Covered W (Recipe.stop none) :=
    Finset.mem_union_left _ (base_none U f m)
  have abort {b : ℕ} (hb : b ≤ m) : Recipe.Covered W (Recipe.reserve b (Recipe.stop none)) :=
    ⟨pool_reserve U f m (base_none U f m) hb, hnone⟩
  have cover : ∀ t : Dialogue q A, FitsPool F U t → ∀ b, b ≤ m →
      ((t.direct law ok price (m-b)).trim b).Covered W := by
    intro t ht
    induction t with
    | stop a =>
      intro b hb
      by_cases hw : price a - (m-b) ≤ b
      · simp only [direct, Recipe.trim, hw, ↓reduceIte, Recipe.Covered]
        exact ⟨by simpa [f, direct, Recipe.trim, hw] using root ht hb,
          Finset.mem_union_left _ (base_stop U f m ht)⟩
      · simpa [direct, Recipe.trim, hw] using abort hb
    | ask i k ih =>
      intro b hb
      by_cases hw : q.price i ≤ b
      · simp only [direct, Recipe.trim, hw, ↓reduceIte, Recipe.Covered]
        refine ⟨by simpa [f, direct, Recipe.trim, hw] using root ht.1 hb, ?_⟩
        intro x hx
        have he : m - (b - q.price i) = m - b + q.price i := by omega
        rw [← he]
        exact ih x (ht.2 x (hf i x hx)) _ (by omega)
      · simpa [direct, Recipe.trim, hw] using abort hb
  refine ⟨W, pool_card U f hu, ?_⟩
  simpa using cover t ht m (le_refl m)

theorem FitsSize.paying_stores {F : ∀ i, Finset (q.Answer i)} {t : Dialogue q A} {N : ℕ}
    (h : FitsSize F t N) (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, P (q.Answer i) (law i) (q.price i))
    (hf : ∀ i x, x ∈ (law i).support → x ∈ F i) (m : ℕ)
    (extra : ∀ i, q.Answer i → ℕ) :
    ((t.paying law ok extra).trim m).Stores (timedSize N m) := by
  obtain ⟨U, hu, ht⟩ := h
  let f : Dialogue q A → ℕ → Recipe P (Option A) :=
    fun t b => (t.paying law ok extra).trim b
  let W := fullPool U f m
  have root {t : Dialogue q A} {b : ℕ} (ht : t ∈ U) (hb : b ≤ m) : f t b ∈ W :=
    Finset.mem_union_left _ (base_node U f m ht hb)
  have hnone : Recipe.Covered W (Recipe.stop none) :=
    Finset.mem_union_left _ (base_none U f m)
  have abort {b : ℕ} (hb : b ≤ m) : Recipe.Covered W (Recipe.reserve b (Recipe.stop none)) :=
    ⟨pool_reserve U f m (base_none U f m) hb, hnone⟩
  have cover : ∀ t : Dialogue q A, FitsPool F U t → ∀ b, b ≤ m →
      ((t.paying law ok extra).trim b).Covered W := by
    intro t ht
    induction t with
    | stop a =>
      intro b hb
      simpa [f, paying, Recipe.trim, Recipe.Covered] using root ht hb
    | ask i k ih =>
      intro b hb
      by_cases hw : q.price i ≤ b
      · simp only [paying, Recipe.trim, hw, ↓reduceIte, Recipe.Covered]
        refine ⟨by simpa [f, paying, Recipe.trim, hw] using root ht.1 hb, ?_⟩
        intro x hx
        by_cases he : extra i x ≤ b - q.price i
        · simp only [he, ↓reduceIte, Recipe.Covered]
          refine ⟨pool_reserve U f m (base_node U f m (pool_root (ht.2 x (hf i x hx))) (by omega))
            (by omega), ?_⟩
          exact ih x (ht.2 x (hf i x hx)) _ (by omega)
        · simpa [Recipe.trim, he] using (abort (b := b - q.price i) (by omega))
      · simpa [paying, Recipe.trim, hw] using abort hb
  exact ⟨W, pool_card U f hu, cover t ht m (le_refl m)⟩

end PathPrinting.Dialogue
