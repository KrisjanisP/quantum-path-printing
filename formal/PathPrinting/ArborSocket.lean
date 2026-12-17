module

public import PathPrinting.ArborTally
public import PathPrinting.ArborBound

@[expose] public section
noncomputable section
open scoped Classical
namespace PathPrinting.Dialogue

variable {Ω Ψ A B S : Type} {q : Menu Ω} {r : Menu Ψ}
  {F : ∀ i, Finset (q.Answer i)} {G : ∀ j, Finset (r.Answer j)}
  {N M : ℕ} {P : q.Index → Prop}

/-- Every reply in the panel, including nulls and zero-probability readings. -/
def Complete {Ω : Type} {q : Menu Ω} (F : ∀ i, Finset (q.Answer i)) :=
  ∀ i x, x ∈ F i

theorem FitsPool.here {U : Finset (Dialogue q A)} {t : Dialogue q A} (h : FitsPool F U t) :
    t ∈ U := by cases t with
  | stop => exact h
  | ask => exact h.1

theorem FitsPool.post {U : Finset (Dialogue q A)} {t : Dialogue q A}
    (ht : FitsPool F U t) (g : A → B) :
    FitsPool F (U.image (fun d => d.post g)) (t.post g) := by
  induction t with
  | stop x => exact Finset.mem_image.mpr ⟨_,ht,rfl⟩
  | ask i k ih => exact ⟨Finset.mem_image.mpr ⟨_,ht.1,rfl⟩,fun x hx => ih x (ht.2 x hx)⟩

theorem FitsSize.post {t : Dialogue q A} (h : FitsSize F t N) (g : A → B) :
    FitsSize F (t.post g) N := by
  obtain ⟨U,hU,ht⟩ := h
  exact ⟨_,Finset.card_image_le.trans hU,ht.post g⟩

/-- An arbitrary output type need not be finite. For all-reply pools,
the terminal labels of the pool suffice for the enclosing dialogue. -/
theorem FitsSize.outputs {t : Dialogue q A} (h : FitsSize F t N) (hf : Complete (q := q) F) :
    ∃ S : Finset A, S.card ≤ N ∧ LeavesIn S t := by
  obtain ⟨U,hU,ht⟩ := h
  let e : A ↪ Dialogue q A := ⟨.stop,fun a b h => Dialogue.stop.inj h⟩
  let W := U.preimage e e.injective.injOn
  have hw : W.card ≤ U.card := by
    rw [← Finset.card_map e (s := W)]
    exact Finset.card_le_card (by intro x hx; obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
                                  exact Finset.mem_preimage.mp ha)
  refine ⟨W,hw.trans hU,?_⟩
  induction t with
  | stop x => exact Finset.mem_preimage.mpr ht
  | ask i k ih => exact fun x => ih x (ht.2 x (hf i x))

def Following (F : ∀ i, Finset (q.Answer i)) (H : Dialogue q A → Prop) :
    Dialogue q A → Prop
  | .stop _ => True
  | .ask i k => ∀ x ∈ F i, H (k x)

/-- One finite piece of code per caller residual and saved register value.
The same continuation can be shared by arbitrarily many entering branches.
The local pool must be chosen before the set of suspended tails `W`. -/
theorem FitsSize.substitute [Fintype S] {t : Dialogue q A}
    (h : FitsSize F t N) (ht : t.Uses P) (D : Dialogue q A → S → Dialogue r B)
    (part : ∀ d : Dialogue q A, d.Uses P → ∀ s,
      ∃ U : Finset (Dialogue r B), U.card ≤ M ∧ ∀ W,
        Following F (fun z => ∀ v, FitsPool G W (D z v)) d →
        FitsPool G (U ∪ W) (D d s)) (s : S) :
    FitsSize G (D t s) (N * Fintype.card S * M) := by
  obtain ⟨V,hV,hv⟩ := h
  have init : ∀ z : Dialogue q A × S,
      ∃ U : Finset (Dialogue r B), U.card ≤ M ∧ (z.1.Uses P → ∀ W,
        Following F (fun a => ∀ v, FitsPool G W (D a v)) z.1 →
        FitsPool G (U ∪ W) (D z.1 z.2)) := by
    rintro ⟨d,v⟩
    by_cases hd : d.Uses P
    · obtain ⟨U,hU,hu⟩ := part d hd v
      exact ⟨U,hU,fun _ => hu⟩
    · exact ⟨∅,by simp,fun he => (hd he).elim⟩
  choose code size run using init
  let J := V ×ˢ (Finset.univ : Finset S)
  let W := J.biUnion code
  have hw : W.card ≤ N * Fintype.card S * M := by
    refine (Finset.card_biUnion_le_card_mul J code M (fun z _ => size z)).trans ?_
    simp only [J,Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV)
  refine ⟨W,hw,?_⟩
  have step (d : Dialogue q A) (hd : d.Uses P) (hVd : d ∈ V) (v : S)
      (hc : Following F (fun z => ∀ u, FitsPool G W (D z u)) d) : FitsPool G W (D d v) := by
    refine (run (d,v) hd W hc).mono (Finset.union_subset ?_ (fun _ hx => hx))
    exact fun _ hx => Finset.mem_biUnion.mpr
      ⟨(d,v), Finset.mem_product.mpr ⟨hVd,Finset.mem_univ _⟩, hx⟩
  induction t generalizing s with
  | stop x => exact step _ ht hv.here s trivial
  | ask i k ih =>
    exact step _ ht hv.here s fun x hx v => ih x (ht.2 x) v (hv.2 x hx)

theorem FitsSize.replace {t : Dialogue q A} (h : FitsSize F t N) (ht : t.Uses P)
    (read : ∀ i, Dialogue r (q.Answer i))
    (hr : ∀ i, P i → Cover G (F i) (read i) M) :
    FitsSize G (t.replaceCalls read) (N*(M+1)) := by
  have hn : N*(M+1) = N * Fintype.card Unit * (M+1) := by simp
  rw [hn]
  apply h.substitute ht (fun d _ => d.replaceCalls read) _ ()
  intro d hd _
  cases d with
  | stop x => exact ⟨{.stop x},by simp,fun _ _ => Finset.mem_union_left _ (by simp)⟩
  | ask i k =>
    obtain ⟨U,hU,hu⟩ := hr i hd.1 (fun x => (k x).replaceCalls read)
    exact ⟨U,hU.trans (Nat.le_succ _),fun W hw => hu W (fun x hx => hw x hx ())⟩

end PathPrinting.Dialogue
