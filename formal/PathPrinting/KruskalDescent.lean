module

public import PathPrinting.KruskalPivot
public import PathPrinting.KruskalCode

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Electrical Balls Paid

theorem code_fits {n d r : ℕ} [NeZero n] (hn : n ≤ 2^d) (D : SimpleGraph (Fin n))
    (hash : Sym2 (Fin n) → Fin (2^r)) :
    Fits D (code d hash) (r+d+d) (unpack n d) := by
  refine ⟨fun e _ => code_bound hn hash e,?_⟩
  intro e _
  rw [unpack_code hn,← Forest.namedEnds_sorted,Forest.namedEnds_spec]

variable {V : Type} {D G : SimpleGraph V} {key : Sym2 V → ℕ} {a b u v x y : V}
    {T δ : ℝ} {d H M n : ℕ} {decode : ℕ → V × V} {step : V → V → Paid (V × V)}

/-- Every descending branch of maximum-key splits fits in the given
depth. Equal-length or balanced children are not required. -/
def Depth (key : Sym2 V → ℕ) : ℕ → {a b : V} → D.Walk a b → Prop
  | 0, _, _, p => p.Nil
  | n+1, a, b, p => ∀ ⦃u v⦄ (l : D.Walk a u) (h : D.Adj u v) (r : D.Walk v b),
      p = l.append (r.cons h) → (∀ e ∈ l.edges, key e < key s(u,v)) →
      (∀ e ∈ r.edges, key e < key s(u,v)) → Depth key n l ∧ Depth key n r

theorem depth_length {p : D.Walk a b} (key : Sym2 V → ℕ) (hl : p.length ≤ n) :
    Depth key n p := by
  induction n generalizing a b with
  | zero => exact Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  | succ n ih =>
    intro u v l h r he _ _
    rw [he,Walk.length_append,Walk.length_cons] at hl
    exact ⟨ih (by omega),ih (by omega)⟩

structure Ready (key : Sym2 V → ℕ) (step : V → V → Paid (V × V)) (T δ : ℝ)
    (n : ℕ) (p : D.Walk a b) : Prop where
  simple : p.IsPath
  depth : Depth key n p
  split : ∀ ⦃u v⦄ (w : D.Walk u v), w.IsSubwalk p → u ≠ v →
    Meets (step u v) (fun e => Split key w e.1 e.2) T δ

theorem prepared [Fintype V] [DecidableEq V] {c : V → ℕ} {P : Settings} {i : Fin (P.clocks+1)}
    {p : (tree D key).Walk a b} (h : Tuned G x y c M P i T) (hd : D ≤ G)
    (hc : Fits D key d decode) (hh : 1 ≤ H) (hm : H ≤ M) (he : 5*P.θ < 1/24)
    (hp : p.IsPath) (hl : p.length ≤ H) (hin : Inside G x M p) (hn : Depth key n p) :
    Ready key (pivot d decode (query P c H i D key)) ((d+1:ℝ)*T) ((d+1:ℝ)*P.η) n p := by
  refine ⟨hp,hn,?_⟩
  intro u v w hw hne
  exact pivot_meets hc (Walk.isPath_of_isSubwalk hw hp) hne h.precision.risk.le
    ((answers h hd hc.inj hh hm he hp hl hin).sub hw)

variable {p : D.Walk a b}

theorem Ready.pos (hp : Ready key step T δ n p) (hne : a ≠ b) : 0 < n := by
  cases n with
  | zero => exact (hne (hp.simple.nil_iff_eq.mp hp.depth)).elim
  | succ => omega

theorem Ready.parts (hp : Ready key step T δ n p) (hs : Split key p u v) :
    ∃ (l : D.Walk a u) (h : D.Adj u v) (r : D.Walk v b), p = l.append (r.cons h) ∧
      l.IsSubwalk p ∧ r.IsSubwalk p ∧
      Ready key step T δ (n-1) l ∧ Ready key step T δ (n-1) r := by
  obtain ⟨l,h,r,he,hl,hr⟩ := hs
  have hl' : l.IsSubwalk p := ⟨.nil, r.cons h, by simpa using he⟩
  have hr' : r.IsSubwalk p := ⟨l.concat h,.nil,by simpa [Walk.concat_append] using he⟩
  refine ⟨l,h,r,he,hl',hr',?_⟩
  cases n with
  | zero =>
    have hlen := Walk.length_eq_zero_iff.mpr hp.depth
    simp [he] at hlen
  | succ n =>
    obtain ⟨dl,dr⟩ := hp.depth l h r he hl hr
    exact ⟨⟨Walk.isPath_of_isSubwalk hl' hp.simple,dl,
      fun _ _ w hw => hp.split w (hw.trans hl')⟩,⟨Walk.isPath_of_isSubwalk hr' hp.simple,dr,
      fun _ _ w hw => hp.split w (hw.trans hr')⟩⟩

end PathPrinting.Blocks.Kruskal
