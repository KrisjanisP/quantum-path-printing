module

public import PathPrinting.HiddenPair
public import PathPrinting.LongChain

@[expose] public section
namespace PathPrinting.Hidden

variable {m b n K : ℕ}

/-- Use disjoint four-vertex pieces with a fixed edge between pieces.
The high, incomplete part of the path and the isolated labels are fixed. -/
def bit (x : Tape m b) (u : ℕ) : Bool :=
  if h : u/4 < m then (x ⟨u/4,h⟩).1 else false

def pos (x : Tape m b) (u : ℕ) : ℕ :=
  if bit x u then
    if u%4 = 1 then u+1 else if u%4 = 2 then u-1 else u
  else u

theorem pos_block (x : Tape m b) (u : ℕ) : pos x u / 4 = u/4 := by
  unfold pos
  split_ifs <;> omega

theorem pos_odd (x : Tape m b) (u : ℕ) : (pos x u + 1)/2 = (u+1)/2 := by
  unfold pos
  split_ifs <;> omega

theorem pos_tail (x : Tape m b) {u : ℕ} (h : 4*m ≤ u) : pos x u = u := by
  simp [pos,bit,show ¬ u/4 < m by omega]

theorem pos_twice (x : Tape m b) (u : ℕ) : pos x (pos x u) = u := by
  have h : bit x (pos x u) = bit x u := by simp only [bit,pos_block]
  rw [pos,h]
  unfold pos
  split_ifs <;> omega

theorem pos_limit (x : Tape m b) (h : 4*m ≤ K) (u : ℕ) : pos x u ≤ K ↔ u ≤ K := by
  by_cases hu : 4*m ≤ u
  · rw [pos_tail x hu]
  · have := pos_block x u
    omega

def order (hn : 4*m ≤ n) (x : Tape m b) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (fun u => ⟨pos x u.val,by
    by_cases h : 4*m ≤ u.val
    · rw [pos_tail x h]; exact u.isLt
    · have := pos_block x u.val
      omega⟩) (fun u => Fin.ext (pos_twice x u.val))

theorem order_val (hn : 4*m ≤ n) (x : Tape m b) (u : Fin n) :
    (order hn x u).val = pos x u.val := rfl

theorem pos_first (x : Tape m b) : pos x 0 = 0 := by simp [pos]

theorem pos_bit (x : Tape m b) (i : Fin m) :
    pos x (4*i.val+1) = if (x i).1 then 4*i.val+2 else 4*i.val+1 := by
  simp [pos,bit,show (4*i.val+1)/4 = i.val by omega,
    show (4*i.val+1)%4 = 1 by omega,i.isLt]

/-- The unique admissible output, in order, even when K is given. -/
def route (hk : K < n) (hm : 4*m ≤ K) (x : Tape m b) : List (Fin n) :=
  List.ofFn fun i : Fin (K+1) => order (hm.trans hk.le) x ⟨i.val,by omega⟩

theorem route_at (hk : K < n) (hm : 4*m ≤ K) (x : Tape m b) (j : ℕ) (hj : j ≤ K) :
    (route hk hm x)[j]? = some (order (hm.trans hk.le) x ⟨j,by omega⟩) := by
  rw [List.getElem?_eq_getElem (by simp [route]; omega)]
  simp only [route,List.getElem_ofFn]

theorem route_ne (hk : K < n) (hm : 4*m ≤ K) (z : Pair m b) :
    route hk hm z.1 ≠ route hk hm (move z) := by
  intro h
  let j := 4*z.2.1.val+1
  have hj : j ≤ K := by unfold j; omega
  have he := congrArg (fun l : List (Fin n) => l[j]?) h
  simp only [route_at hk hm _ j hj,Option.some.injEq,Fin.ext_iff,order_val,j,pos_bit,move_at] at he
  cases e : (z.1 z.2.1).1 <;> simp [e] at he

def graph (hk : K < n) (hm : 4*m ≤ K) (x : Tape m b) :=
  chain K (order (hm.trans hk.le) x)

def first (hk : K < n) : Fin n := ⟨0,by omega⟩
def last (hk : K < n) : Fin n := ⟨K,hk⟩

theorem route_spec (hk : K < n) (hm : 4*m ≤ K) (x : Tape m b)
    (p : (graph hk hm x).Walk (first hk) (last hk)) (hp : p.IsPath) :
    p.support = route hk hm x := by
  obtain ⟨hl,hi⟩ := chain_support (K := K) (s := first hk) (t := last hk) (order (hm.trans hk.le) x)
    (pos_first x) (pos_tail x hm) p hp
  apply List.ext_getElem
  · rw [p.length_support,route,List.length_ofFn]
    exact congrArg Nat.succ hl
  intro j hj _
  apply Fin.ext
  have h := hi j hj
  rw [order_val] at h
  simp only [route,List.getElem_ofFn,order_val]
  exact (pos_twice x _).symm.trans (congrArg (pos x) h)

end PathPrinting.Hidden
