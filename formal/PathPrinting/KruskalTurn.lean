module

public import PathPrinting.KruskalTriple
public import PathPrinting.KruskalDescent
public import PathPrinting.TreeFork

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph Paid

variable {V : Type} {D : SimpleGraph V} {key : Sym2 V → ℕ} {a b c u v : V}
    {i j k n : ℕ} {T δ : ℝ} {step : V → V → Paid (V × V)}
    {p : (tree D key).Walk a b} {q : (tree D key).Walk b c} {r : (tree D key).Walk c a}

/-- Invariant for the median search. Paths and heights occur only
in the proof. Charge each side's depth separately. -/
def Frame (D : SimpleGraph V) (key : Sym2 V → ℕ) (step : V → V → Paid (V × V))
    (T δ : ℝ) (n : ℕ) (a b c : V) : Prop :=
  ∃ (i j k : ℕ) (p : (tree D key).Walk a b) (q : (tree D key).Walk b c)
    (r : (tree D key).Walk c a), i+j+k ≤ n ∧
      Ready key step T δ i p ∧ Ready key step T δ j q ∧ Ready key step T δ k r

theorem spin {m : V} (h : Median D b c a m) : Median D a b c m := by
  have rev {x y : V} (h : OnRoute D x y m) : OnRoute D y x m := by
    obtain ⟨w,hw,hm⟩ := h
    exact ⟨w.reverse,hw.reverse,by simpa using hm⟩
  exact ⟨rev h.2.1,rev h.2.2,h.1⟩

/-- For oppositely oriented reports on consecutive sides, both
incident sides shorten to split children. The third is untouched. -/
theorem turn (hi : Set.InjOn key D.edgeSet)
    (hp : Ready key step T δ i p) (hq : Ready key step T δ j q) (hr : Ready key step T δ k r)
    (hn : i+j+k ≤ n+1) (he : Split key p u v) (hf : Split key q v u) :
    Frame D key step T δ n a u c ∧
      ∀ m, Median (tree D key) a u c m → Median (tree D key) a b c m := by
  obtain ⟨l,h,s,heq,hl,_,pl,_⟩ := hp.parts he
  obtain ⟨t,g,w,_,_,hw,_,qw⟩ := hq.parts hf
  have hpos : 0 < i := hp.pos (fun hab => by
    have hz := (hp.simple.nil_iff_eq.mpr hab).length_eq_zero
    simp [heq] at hz)
  refine ⟨⟨i-1,j-1,k,l,w,r,by omega,pl,qw,hr⟩,?_⟩
  intro m hm
  exact ⟨⟨p,hp.simple,hl.support_subset ((on_unique (forest hi) pl.simple).mp hm.1)⟩,
    hm.2.1,⟨q,hq.simple,hw.support_subset ((on_unique (forest hi) qw.simple).mp hm.2.2)⟩⟩

end PathPrinting.Blocks.Kruskal
