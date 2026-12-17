module

public import PathPrinting.KruskalAsk

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid

variable {V : Type} {D : SimpleGraph V} {key : Sym2 V → ℕ} {a b : V}
    {p : (tree D key).Walk a b} {T δ : ℝ}
    {d : ℕ} {decode : ℕ → V × V} {read : V → V → ℕ → Paid Bool}

/-- Decode the edge name and ask one extra question for its direction. -/
def pivot (d : ℕ) (decode : ℕ → V × V) (read : V → V → ℕ → Paid Bool)
    (a b : V) : Paid (V × V) :=
  (locate (read a b) d 0).seq fun m =>
    let e := decode m
    (read a e.1 m).send fun yes => if yes then e else e.swap

theorem pivot_meets (hc : Fits D key d decode) (hp : p.IsPath) (hne : a ≠ b)
    (hδ : 0 ≤ δ) (hr : Answers D key read p T δ) :
    Meets (pivot d decode read a b) (fun e => Split key p e.1 e.2)
      ((d+1:ℝ)*T) ((d+1:ℝ)*δ) := by
  obtain ⟨u,v,hs,_⟩ := first_connection hc.inj hp hne
  rw [pivot,add_mul,add_mul,one_mul,one_mul]
  apply (maximum_meets hc hp hδ hr hs).seq hδ
  rintro m rfl
  have ho := hc.extract _ (edgeSet_mono (tree_le D key) (p.edges_subset_edgeSet hs.top.1))
  obtain ⟨hu,_,hv⟩ := hs.sides
  have hh := hs
  obtain ⟨l,h,r,heq,_⟩ := hs
  have hleft : l.IsSubwalk p := ⟨.nil, r.cons h, by simpa using heq⟩
  have hright : (l.concat h).IsSubwalk p := by
    refine ⟨.nil,r,?_⟩
    simpa only [Walk.nil_append,Walk.concat_append] using heq
  have hd : decode (key s(u,v)) = (u,v) ∨ decode (key s(u,v)) = (v,u) := by
    rcases Sym2.eq_iff.mp ho with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)
  rcases hd with hd|hd
  · simp only [hd]
    apply (hr l hleft _).send
    exact fun _ ht => by simpa only [ht.mpr hu,↓reduceIte] using hh
  · simp only [hd]
    apply (hr (l.concat h) hright _).send
    intro z ht
    rw [ite_eq_right (mt ht.mp hv)]
    exact hh

theorem pivot_bound {C : ℕ} (h : ∀ a b k, Bound (read a b k) C)
    (d : ℕ) (decode : ℕ → V × V) (a b : V) : Bound (pivot d decode read a b) ((d+1)*C) := by
  rw [pivot,Nat.succ_mul]
  exact (locate_bound (h a b) d 0).seq fun m => (h a _ m).send _

end PathPrinting.Blocks.Kruskal
