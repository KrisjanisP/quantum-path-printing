module

public import PathPrinting.EdgeRegion

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V)

def sideBlock (a : Q.Address n k) : Prop :=
  ∃ u v, a = .inl (p,.inr (i,.inr (j,true,u,v)))

def testBlock (a : Q.Address n k) : Prop :=
  ∃ z u v, a = .inl (p,.inr (i,.inl (z,u,v)))

/-- In the only overlap case the first test is already known false. -/
def orientScan (z : G.edgeSet) : Q.Scan n k (Option (V × V)) :=
  (Q.sense n k p i (some z) x y).bind fun b =>
    if b then .stop none else
    let a := (net G).tail z
    let c := (net G).head z
    if y = a then .stop (some (c,a)) else
      .get (Q.edgeMenu n k) (.inl (p,.inr (i,.inl (some z,x,a))))
        (fun r : ℝ => if 1/8 < r then some (a,c) else some (c,a))

theorem orient_eval (z : G.edgeSet) (w : Q.Observations k × Q.Samples) :
    (Q.orientScan n k p i x y z).eval w =
      orient (net G) y (fun e => Q.present (Q.slice w.1 p) i (some e) x) z := by
  by_cases hy : y = (net G).tail z
  · subst y
    simp [orientScan,eval_bind,sense,Dialogue.get,eval,orient,present,slice,edgeMenu]
    split <;> simp_all [eval]
  · simp [orientScan,eval_bind,sense,Dialogue.get,eval,orient,present,slice,edgeMenu,hy]
    split <;> simp_all [eval]

theorem orient_block (z : G.edgeSet) :
    (Q.orientScan n k p i x y z).Block (Q.testBlock n k p i)
      (n*Q.rate i + n*Q.rate i) := by
  let a : Q.Address n k := .inl (p,.inr (i,.inl (some z,x,y)))
  have h : (Q.sense n k p i (some z) x y).Block (fun b => b = a) (n*Q.rate i) :=
    .get rfl (Nat.mul_le_mul_left n (le_max_left _ _))
  rw [orientScan]
  apply h.bind (T := fun b => Q.testBlock n k p i b ∧ b ≠ a)
  · intro b
    dsimp only
    split
    · exact .stop _ _ _
    split
    · exact .stop _ _ _
    · rename_i hy
      refine .get ⟨⟨_,_,_,rfl⟩,?_⟩ (Nat.mul_le_mul_left n (le_max_left _ _))
      intro he
      have h₁ := (Prod.mk.inj (Sum.inl.inj he)).2
      have h₂ := (Prod.mk.inj (Sum.inr.inj h₁)).2
      exact hy (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h₂)).2).2.symm
  · rintro _ rfl; exact ⟨_,_,_,rfl⟩
  · exact fun _ h => h.1
  · exact fun _ he hb => hb.2 he

/-- Save the baseline once. If a side has its address, use that same
reading even on inconsistent reports. Other side addresses are distinct. -/
def judgeScan (u v : V) : Q.Scan n k (Option (V × V)) :=
  (Q.lengthRead n k p i j x y).bind fun total =>
    (if u = y then .stop total else Q.lengthRead n k p i j x u).bind fun left =>
      (if v = x then .stop total else Q.lengthRead n k p i j v y).bind fun right =>
        .stop (if 5*left ≤ 4*total ∧ 5*right ≤ 4*total then some (u,v) else none)

theorem judge_eval (u v : V) (w : Q.Observations k × Q.Samples) :
    (Q.judgeScan n k p i j x y u v).eval w =
      let len := Q.lengthAt (Q.slice w.1 p) i j
      if 5*len x u ≤ 4*len x y ∧ 5*len v y ≤ 4*len x y then some (u,v) else none := by
  by_cases hu : u = y <;> by_cases hv : v = x <;>
    simp only [judgeScan,eval_bind,hu,hv,↓reduceIte,eval,length_eval] <;> rfl

theorem judge_block (u v : V) :
    (Q.judgeScan n k p i j x y u v).Block (Q.sideBlock n k p i j)
      (n*Q.rate i + (n*Q.rate i + n*Q.rate i)) := by
  let key := fun a b : V => (Sum.inl (p,.inr (i,.inr (j,true,a,b))) : Q.Address n k)
  let S := fun a => Q.sideBlock n k p i j a ∧ a ≠ key x y
  let T := fun a => a = key x u ∧ u ≠ y
  let U := fun a => a = key v y ∧ v ≠ x
  have hl (t : ℝ) : (if u = y then .stop t else Q.lengthRead n k p i j x u).Block T
      (n*Q.rate i) := by
    split
    · exact .stop _ _ _
    · exact (Q.length_block n k p i j x u).mono (fun _ ha => ⟨ha,by assumption⟩) le_rfl
  have hr (t : ℝ) : (if v = x then .stop t else Q.lengthRead n k p i j v y).Block U
      (n*Q.rate i) := by
    split
    · exact .stop _ _ _
    · exact (Q.length_block n k p i j v y).mono (fun _ ha => ⟨ha,by assumption⟩) le_rfl
  rw [judgeScan]
  apply (Q.length_block n k p i j x y).bind (T := S)
  · intro t
    apply (hl t).bind (T := U)
    · intro l
      apply (hr t).bind (T := fun _ => False) (c := 0)
      · exact fun _ => .stop _ _ _
      · exact fun _ h => h
      · exact fun _ h => h.elim
      · exact fun _ _ h => h
    · rintro _ ⟨rfl,h⟩; exact ⟨⟨_,_,rfl⟩,by intro he; cases he; contradiction⟩
    · rintro _ ⟨rfl,h⟩; exact ⟨⟨_,_,rfl⟩,by intro he; cases he; contradiction⟩
    · rintro _ ⟨rfl,h⟩ ⟨he,_⟩; simp [key,h] at he
  · rintro _ rfl; exact ⟨_,_,rfl⟩
  · exact fun _ h => h.1
  · exact fun _ he h => h.2 he

def attemptScan : Option G.edgeSet → Q.Scan n k (Option (V × V))
  | none => .stop none
  | some z => (Q.orientScan n k p i x y z).bind fun o =>
      match o with
      | none => .stop none
      | some (u,v) => Q.judgeScan n k p i j x y u v

theorem attempt_eval (d : Option G.edgeSet) (w : Q.Observations k × Q.Samples) :
    (Q.attemptScan n k p i j x y d).eval w = Q.attempt (Q.slice w.1 p) i j x y d := by
  cases d with
  | none => rfl
  | some z =>
    rw [attemptScan,eval_bind,orient_eval,attempt,consider]
    cases orient (net G) y (fun e => Q.present (Q.slice w.1 p) i (some e) x) z with
    | none => rfl
    | some uv => exact Q.judge_eval n k p i j x y uv.1 uv.2 w

theorem attempt_block (d : Option G.edgeSet) :
    (Q.attemptScan n k p i j x y d).Block
      (fun a => ∃ t, a = .inl (p,t)) (5*(n*Q.rate i)) := by
  cases d with
  | none => exact .stop _ _ _
  | some z =>
    rw [attemptScan,show 5*(n*Q.rate i) = n*Q.rate i + n*Q.rate i +
      (n*Q.rate i + (n*Q.rate i + n*Q.rate i)) by omega]
    apply (Q.orient_block n k p i x y z).bind (T := Q.sideBlock n k p i j)
    · rintro (_|⟨u,v⟩)
      · exact .stop _ _ _
      · exact Q.judge_block n k p i j x y u v
    · rintro _ ⟨_,_,_,rfl⟩; exact ⟨_,rfl⟩
    · rintro _ ⟨_,_,rfl⟩; exact ⟨_,rfl⟩
    · rintro _ ⟨_,_,_,rfl⟩ ⟨_,_,he⟩; cases he

end PathPrinting.Forest.Search
