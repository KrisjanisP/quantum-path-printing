module

public import PathPrinting.BallNode
public import PathPrinting.BallSamples

@[expose] public section
noncomputable section
namespace PathPrinting

theorem Paid.collect_support {X : Type} {n : ℕ} {a : Fin n → Paid X}
    {w : Fin n → X} {t : ℕ} (h : (w,t) ∈ (collect n a).support) (i : Fin n) :
    ∃ k, (w i,k) ∈ (a i).support := by
  induction n generalizing t with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [collect] at h
    obtain ⟨⟨x,u⟩,hx,hh⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨b,hb,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    obtain ⟨⟨l,j⟩,hl,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    have hw : Fin.cons x l = w := congrArg Prod.fst he
    subst w
    cases i using Fin.cases with
    | zero => exact ⟨u,by simpa using hx⟩
    | succ i => simpa using ih hl i

namespace Balls
open SimpleGraph Paid Locality

variable {V : Type} [LinearOrder V]

def pairKeys (X Y : Finset V) :=
  (X.sort (· ≤ ·)).flatMap fun x => (Y.sort (· ≤ ·)).map fun y => (x,y)

theorem pairKeys_mem {X Y : Finset V} {x y : V} :
    (x,y) ∈ pairKeys X Y ↔ x ∈ X ∧ y ∈ Y := by
  simp [pairKeys]

theorem pairKeys_length (X Y : Finset V) : (pairKeys X Y).length = X.card * Y.card := by
  have hl (xs ys : List V) :
      (xs.flatMap fun x => ys.map fun y => (x,y)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [pairKeys,hl]

def repliesGrid (pairs : List (V × V)) (v : Fin pairs.length → List V) : Grid V :=
  List.ofFn fun i => (pairs[i], (v i).length, .inl (v i))

/-- Query every ordered boundary pair once, in sorted order. -/
def queryGrid (tail : V → V → Paid (List V)) (X Y : Finset V) : Paid (Grid V) :=
  let pairs := pairKeys X Y
  (Paid.collect pairs.length fun i => tail (pairs[i]).1 (pairs[i]).2).send (repliesGrid pairs)

theorem getCell_mem (g : Grid V) (x y : V) (h : ∃ c, ((x,y),c) ∈ g) :
    ((x,y),getCell g x y) ∈ g := by
  induction g with
  | nil => simp at h
  | cons a g ih =>
    obtain ⟨⟨u,v⟩,c⟩ := a
    rw [getCell]
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      exact List.mem_cons_self
    · rename_i hn
      obtain ⟨b,hb⟩ := h
      rcases List.mem_cons.mp hb with he | he
      · cases he; exact (hn ⟨rfl,rfl⟩).elim
      · exact List.mem_cons_of_mem _ (ih ⟨_,he⟩)

theorem repliesGrid_hit {l : List (V × V)} {x y : V} (h : (x,y) ∈ l)
    (v : Fin l.length → List V) :
    ∃ i, l[i] = (x,y) ∧ getCell (repliesGrid l v) x y = ((v i).length,.inl (v i)) := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  have hh : ∃ c, ((x,y),c) ∈ repliesGrid l v := by
    refine ⟨((v j).length,.inl (v j)), List.mem_ofFn.mpr ⟨j,?_⟩⟩
    exact congrArg (fun z => (z,(v j).length,Sum.inl (β := V) (v j))) hj
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (getCell_mem _ _ _ hh)
  exact ⟨i,congrArg Prod.fst hi,(congrArg Prod.snd hi).symm⟩

variable {G : SimpleGraph V} {s t : V} {p : G.Walk s t} {b A R : ℕ}
  {I : Span p.length} {η T δ : ℝ} {X Y : Finset V} {tail : V → V → Paid (List V)}

theorem queryGrid_spec (ht : 0 ≤ T) (hd : 0 ≤ δ) (hx : X.card ≤ A) (hy : Y.card ≤ A)
    (ha : ∀ x ∈ X, ∀ y ∈ Y, Meets (tail x y) (fun l => Route G x y l ∧ l.length ≤ R) T δ) :
    Meets (queryGrid tail X Y) (fun g => GoodReply p b A R η I X Y (.inl g))
      ((A:ℝ)^2*T) ((A:ℝ)^2*δ) := by
  let l := pairKeys X Y
  have hok (i : Fin l.length) : l[i].1 ∈ X ∧ l[i].2 ∈ Y :=
    pairKeys_mem.mp (List.get_mem l i)
  have h := collect_meets hd (fun i : Fin l.length => tail l[i].1 l[i].2)
    (fun i v => Route G l[i].1 l[i].2 v ∧ v.length ≤ R)
    (fun i => ha _ (hok i).1 _ (hok i).2)
  have hl : (l.length:ℝ) ≤ (A:ℝ)^2 := by
    dsimp [l]
    rw [pairKeys_length,pow_two]
    exact_mod_cast Nat.mul_le_mul hx hy
  apply (h.weaken (fun _ q => q) (mul_le_mul_of_nonneg_right hl ht)
    (mul_le_mul_of_nonneg_right hl hd)).send
  intro v hv
  refine ⟨by simp [repliesGrid,pairKeys_length],?_⟩
  intro x hx y hy
  obtain ⟨i,hi,he⟩ := repliesGrid_hit (pairKeys_mem.mpr ⟨hx,hy⟩) v
  have hr := hv i
  change Route G l[i].1 l[i].2 (v i) ∧ _ at hr
  change l[i] = (x,y) at hi
  rw [hi] at hr
  obtain ⟨⟨w,hw,hv'⟩,hu⟩ := hr
  have hl' : (v i).length = G.dist x y := by simp [hv',hw]
  exact ⟨v i,he.trans (by rw [hl']),⟨w,hw,hv'⟩,hl'.symm.trans_le hu⟩

theorem queryGrid_tail (ht : ∀ x y l i, (l,i) ∈ (tail x y).support → l.length ≤ R)
    {g : Grid V} {u : ℕ} (hg : (g,u) ∈ (queryGrid tail X Y).support)
    {x y : V} (hx : x ∈ X) (hy : y ∈ Y) {l : List V} (hl : (getCell g x y).2 = .inl l) :
    l.length ≤ R := by
  obtain ⟨⟨v,i⟩,hv,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hg
  have he' : repliesGrid (pairKeys X Y) v = g := congrArg Prod.fst he
  subst g
  obtain ⟨j,_,hj⟩ := repliesGrid_hit (pairKeys_mem.mpr ⟨hx,hy⟩) v
  obtain ⟨k,hk⟩ := collect_support hv j
  rw [hj] at hl
  cases hl
  exact ht _ _ _ k hk

end Balls
end PathPrinting
