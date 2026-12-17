module

public import PathPrinting.CutFront
public import Mathlib.Data.List.Forall2

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Locality

variable {V : Type} {D G : SimpleGraph V} {s t x y : V}
  {p : D.Walk x y} {o : G.Walk s t} {d : List (Visit V)} {n i k : ℕ}

def Visit.atSpan (v : ℕ → V) (w : Visit V) (I : Span n) : Prop :=
  v I.left = w.src ∧ v I.right = w.dst ∧ I.len = w.width

/-- Every occurrence has its own interval, even before converting the
list to a finite set for the profile estimates. -/
structure Placed (v : ℕ → V) (i k : ℕ) (d : List (Visit V)) (J : List (Span n)) : Prop where
  inside : ∀ I ∈ J, i ≤ I.left ∧ I.right ≤ i+k
  order : J.Pairwise (fun a b => a.right ≤ b.left)
  matchesAt : List.Forall₂ (Visit.atSpan v) d J

theorem Placed.join {v : ℕ → V} {l r : ℕ} {a b : List (Visit V)} {A B : List (Span n)}
    (ha : Placed v i l a A) (hb : Placed v (i+l+1) r b B) :
    Placed v i (l+1+r) (a++b) (A++B) := by
  constructor
  · intro I hI
    rcases List.mem_append.mp hI with h|h
    · have := ha.inside I h
      omega
    · have := hb.inside I h
      omega
  · rw [List.pairwise_append]
    refine ⟨ha.order,hb.order,?_⟩
    intro I hI J hJ
    have := ha.inside I hI
    have := hb.inside J hJ
    omega
  · have H := ha.matchesAt
    clear ha
    induction H with
    | nil => exact hb.matchesAt
    | cons h _ ih => exact .cons h ih

theorem Front.sub (h : Front D x y d) : ∀ w ∈ d, w.graph ≤ D := by
  induction h with
  | skip => simp
  | take => simp
  | fork hl hr _ _ _ _ ihl ihr =>
    intro w hw
    rcases List.mem_append.mp hw with ha|hb
    · exact (ihl w ha).trans hl
    · exact (ihr w hb).trans hr

/-- Complete pending pieces by shortest walks. The same completion
works at every offset, so it can later replace the whole interval in
an ambient optimum. No finished left or right subtree is required. -/
theorem Front.path (h : Front D x y d) :
    ∃ q : D.Walk x y, q.length = D.dist x y ∧
      ∀ (n i : ℕ) (v : ℕ → V), i+q.length ≤ n →
        (∀ k ≤ q.length, v (i+k) = q.getVert k) →
        ∃ J : List (Span n), Placed v i q.length d J := by
  induction h with
  | skip hr =>
    obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
    exact ⟨q,hq,fun _ _ _ _ _ => ⟨[],⟨by simp,.nil,.nil⟩⟩⟩
  | take hl =>
    obtain ⟨q,hq⟩ := (dist_ne_zero_iff_ne_and_reachable.mp hl.ne').2.exists_walk_length_eq_dist
    refine ⟨q,hq,?_⟩
    intro n i v hn hv
    let I : Span n := ⟨i,i+q.length,by omega,hn⟩
    refine ⟨[I],⟨by simp [I],by simp,?_⟩⟩
    exact .cons ⟨by simpa [I] using hv 0 (Nat.zero_le _),
      by simpa [I] using hv q.length le_rfl,
      by simp [I,Span.len,Visit.width,hq]⟩ .nil
  | fork hl hr adj ht _ _ ihl ihr =>
    obtain ⟨l,hl',al⟩ := ihl
    obtain ⟨r,hr',ar⟩ := ihr
    let q := (l.mapLe hl).append (Walk.cons adj (r.mapLe hr))
    have hlen : q.length = l.length+1+r.length := by
      simp only [q,Walk.length_append,Walk.length_mapLe,Walk.length_cons]
      omega
    refine ⟨q,by rw [hlen,hl',hr',ht],?_⟩
    intro n i v hn hv
    obtain ⟨A,hA⟩ := al n i v (by omega) (by
      intro k hk
      rw [hv k (by omega)]
      simp only [q,Walk.getVert_append',Walk.length_mapLe,ite_eq_left hk,Walk.mapLe,Walk.getVert_map]
      rfl)
    obtain ⟨B,hB⟩ := ar n (i+l.length+1) v (by omega) (by
      intro k hk
      rw [show i+l.length+1+k = i+(l.length+1+k) by omega,hv _ (by omega)]
      unfold q
      rw [Walk.getVert_append,Walk.length_mapLe,ite_eq_right (by omega),
        show l.length+1+k-l.length = k+1 by omega,Walk.getVert_cons_succ]
      simp [Walk.mapLe])
    rw [hlen]
    exact ⟨A++B,hA.join hB⟩

theorem Front.ambient (h : Front D x y d) (hd : D ≤ G) (hp : p.length = D.dist x y)
    (ho : o.length = G.dist s t) (hw : (p.mapLe hd).IsSubwalk o) :
    ∃ (q : D.Walk x y) (a : G.Walk s x) (b : G.Walk y t),
      q.length = p.length ∧ o = (a.append (p.mapLe hd)).append b ∧
      let u := (a.append (q.mapLe hd)).append b
      u.length = G.dist s t ∧
      ∃ J : List (Span u.length), Placed u.getVert a.length p.length d J := by
  obtain ⟨q,hq,hJ⟩ := h.path
  have he := hq.trans hp.symm
  obtain ⟨a,b,heq,hs,_⟩ := substitute_optimum hd o ho p q hw he
  refine ⟨q,a,b,he,heq,hs,?_⟩
  rw [← he]
  apply hJ
  · simp
  · intro k hk
    rw [Walk.getVert_append',Walk.length_append,Walk.length_mapLe,ite_eq_left (by omega),
      Walk.getVert_append,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    simp [Walk.mapLe]

end PathPrinting.Electrical
