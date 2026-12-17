module

public import PathPrinting.ArborLocalMirror
public import PathPrinting.ArborSpectators

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo

variable {n u p q r l d : ℕ}

def silent (v : Word d) (ys : Replies r l) :=
  (empty (d+(r+l*r))).bit (indexBits _ (spectators d r l v ys))

theorem silent_eq (v : Word d) (ys : Replies r l) :
    silent v ys = decide (v = zero d ∧ ys = clearReplies r l) := by
  rw [silent,Test.bit_eq]
  exact silence_eq _ _ _ _ _

local notation "s" => u+1+(p+q)

/-- Every vertex label, auxiliary branch and slot has a physical slice.
Only the middle sign and swap see the enable and vertex controls. -/
def wired (u n p q : ℕ) (mark : Fin (2^u) → Bool) (armed : Bool)
    (x : Word (u+1+(p+q)) → ℝ) (z : Word (u+1+(p+q))) : ℝ :=
  let e := room u p q
  let j := e z
  let ok := armed && (below u n).bit j.1 && !mark j.1
  reflect p q ok (fun i => x (e.symm (j.1,i))) j.2

theorem wired_off (n : ℕ) (mark : Fin (2^u) → Bool) (x : Word s → ℝ) :
    wired u n p q mark false x = x := by
  funext z
  simp only [wired,Bool.false_and,reflect_bypass,Prod.mk.eta,Equiv.symm_apply_apply]

private theorem vertex_at (T : Set (Fin n)) (x : Fin n × Loc p q → ℝ)
    (v : Fin n) (i : Loc p q) :
    vertexMap p q T x (v,i) = by
      classical
      exact if v ∈ T then x (v,i) else mirror (fun j => x (v,j)) i := by
  classical
  change byVertex T (fun a j => x (a,j)) v i = _
  by_cases hv : v ∈ T <;> simp [byVertex,hv]

variable (h : n ≤ 2^u) (p q) (m : Fin (2^u) → Bool)
local notation "enc" => bus (indexLabel h) p q

theorem wired_on (x : Word s → ℝ) (v : Fin n) (i : Loc p q) :
    wired u n p q m true x (enc (v,i)) =
      vertexMap p q {a | m (Fin.castLE h a) = true} (x ∘ enc) (v,i) := by
  let y := fun j : Aisle p q => x ((room u p q).symm (Fin.castLE h v,j))
  have hy : y ∘ seats p q = fun j => x (enc (v,j)) := by
    funext j
    rw [Function.comp_apply,show y (seats p q j) = x ((room u p q).symm
      (Fin.castLE h v,seats p q j)) from rfl,← room_bus h,Equiv.symm_apply_apply]
  simp only [wired,room_bus,below_bit h,show (Fin.castLE h v).val < n from v.isLt,
    decide_true,Bool.true_and]
  rw [vertex_at]
  cases hm : m (Fin.castLE h v) with
  | false =>
    have hr := congrFun (reflect_on y) i
    rw [hy] at hr
    simp only [Set.mem_ofPred_eq,hm,Bool.false_eq_true,↓reduceIte]
    exact hr
  | true =>
    have hr := congrFun hy i
    simp only [Bool.not_true,reflect_bypass,Set.mem_ofPred_eq,hm,ite_true]
    exact hr

theorem wired_miss (x : Word s → ℝ) (z : Word s) (hz : ¬∃ i, enc i = z) :
    wired u n p q m true x z = x z := by
  obtain ⟨⟨a,b,j⟩,rfl⟩ := (room u p q).symm.surjective z
  simp only [wired,Equiv.apply_symm_apply,below_bit h,Bool.true_and]
  by_cases ha : a.val < n
  · let v : Fin n := ⟨a.val,ha⟩
    rcases seats_or (p := p) (q := q) (b,j) with ⟨i,hi⟩ | ⟨hb,hj⟩
    · apply (hz ⟨(v,i),?_⟩).elim
      apply (room u p q).injective
      rw [room_bus,hi,Equiv.apply_symm_apply]
      rfl
    · change b = false at hb
      subst b
      rw [reflect_off _ _ _ hj]
  · simp only [ha,decide_false,Bool.false_and,reflect_bypass]

def light (u n p q : ℕ) (m : Fin (2^u) → Bool) (on : Bool)
    (x : Field (u+1+(p+q)) r l) : Field (u+1+(p+q)) r l :=
  WithLp.toLp 2 fun z =>
    wired u n p q m (on && silent z.1.2 z.2) (fun j => x ((j,z.1.2),z.2)) z.1.1

theorem light_eq (on : Bool) (x : Field s r l) :
    light u n p q m on x = if on then waveMap (padMap (ready s r l)
      (padMap (clean enc) (vertexMap p q {a | m (Fin.castLE h a) = true}))) x else x := by
  apply WithLp.ofLp_injective
  funext z
  rcases z with ⟨⟨y,v⟩,t⟩
  cases on with
  | false =>
    change wired u n p q m false (fun j => x ((j,v),t)) y = _
    rw [wired_off]
    rfl
  | true =>
    let M := vertexMap p q {a | m (Fin.castLE h a) = true}
    change wired u n p q m (true && silent v t) (fun j => x ((j,v),t)) y =
      padMap (ready s r l) (padMap (clean enc) M) x.ofLp ((y,v),t)
    rw [Bool.true_and,silent_eq]
    by_cases ht : t = clearReplies r l
    · subst t
      refine Eq.trans ?_ (padMap_apply (ready s r l) (padMap (clean enc) M) x.ofLp (y,v)).symm
      by_cases hv : v = zero s
      · subst v
        rw [decide_eq_true (And.intro rfl rfl)]
        by_cases hy : ∃ i, enc i = y
        · obtain ⟨⟨a,i⟩,rfl⟩ := hy
          refine Eq.trans ?_ (padMap_apply (clean enc) M (x.ofLp ∘ ready s r l) (a,i)).symm
          exact wired_on p q h m _ a i
        · rw [wired_miss p q h _ _ _ hy,padMap_off]
          · rfl
          rintro ⟨i,hi⟩
          exact hy ⟨i,congrArg Prod.fst hi⟩
      · rw [decide_eq_false (fun h => hv h.1),wired_off,padMap_off]
        · rfl
        rintro ⟨i,hi⟩
        exact hv (congrArg Prod.snd hi.symm)
    · rw [decide_eq_false (fun h => ht h.2),wired_off,padMap_off]
      rintro ⟨i,hi⟩
      exact ht (congrArg Prod.snd hi.symm)

end PathPrinting.Physical.Halo
