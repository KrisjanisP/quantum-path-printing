module

public import PathPrinting.ReversibleScan

@[expose] public section
namespace PathPrinting.SeedWalk.Ladder

abbrev Bank (u : ℕ) := Fin (u+1) → Bool

inductive Gate (u : ℕ)
  | carry (i : Fin u)
  | sum (i : Fin u)

def Gate.act {u : ℕ} (y : BitVec u) : Gate u → BitVec u × Bank u → BitVec u × Bank u
  | .carry i, (x, s) =>
    (x, Function.update s i.succ
      (s i.succ ^^ Bool.atLeastTwo (x.getLsbD i.val) (y.getLsbD i.val) (s i.castSucc)))
  | .sum i, (x, s) =>
    (x ^^^ (if y.getLsbD i.val ^^ s i.castSucc then BitVec.twoPow u i.val else 0), s)

theorem Gate.act_involutive {u : ℕ} (y : BitVec u) (g : Gate u)
    (s : BitVec u × Bank u) : g.act y (g.act y s) = s := by
  rcases s with ⟨x, s⟩
  cases g with
  | carry i =>
    have h : i.castSucc ≠ i.succ := by
      intro e
      have := congrArg Fin.val e
      simp at this
    simp only [Gate.act, Function.update_self, Function.update_of_ne h]
    congr 1
    funext a
    by_cases ha : a = i.succ
    · subst a
      simp
    · simp [Function.update_of_ne ha]
  | sum i =>
    simp [Gate.act, BitVec.xor_assoc]

def run {u : ℕ} (p : List (Gate u)) (y : BitVec u)
    (s : BitVec u × Bank u) : BitVec u × Bank u :=
  p.foldl (fun s g => g.act y s) s

theorem run_append {u : ℕ} (p q : List (Gate u)) (y : BitVec u)
    (s : BitVec u × Bank u) : run (p ++ q) y s = run q y (run p y s) := by
  simp [run, List.foldl_append]

theorem run_reverse {u : ℕ} (p : List (Gate u)) (y : BitVec u)
    (s : BitVec u × Bank u) : run p.reverse y (run p y s) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons]
    change run (p.reverse ++ [g]) y (run p y (g.act y s)) = s
    rw [run_append, ih]
    exact g.act_involutive y s

def tail (u : ℕ) : (m : ℕ) → m ≤ u → List (Gate u)
  | 0, _ => []
  | k+1, h =>
    let i : Fin u := ⟨u - (k+1), by omega⟩
    [Gate.carry i] ++ tail u k (by omega) ++ [Gate.carry i, Gate.sum i]

def gates (u : ℕ) : List (Gate u) := tail u u le_rfl

theorem tail_length (u m : ℕ) (h : m ≤ u) :
    (tail u m h).length = 3*m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [tail, ih, Nat.mul_succ]

theorem gates_length (u : ℕ) : (gates u).length = 3*u := by
  exact tail_length u u le_rfl

theorem sum_bit {u : ℕ} (i : Fin u) (x y : BitVec u) (s : Bank u) (j : ℕ) :
    ((Gate.sum i).act y (x, s)).1.getLsbD j =
      (x.getLsbD j ^^ (decide (i.val = j) && (y.getLsbD i.val ^^ s i.castSucc))) := by
  simp only [Gate.act, BitVec.getLsbD_xor]
  by_cases h : i.val = j
  · subst j
    cases (y.getLsbD i.val ^^ s i.castSucc) <;> simp [i.isLt]
  · split <;> simp_all

/-- At the entrance to a suffix, just its first carry is needed.
The low data bits stay intact while all the higher bits are summed.
This lets the returning sweep erase the outgoing carry before it
changes the data bit that generated it. -/
theorem tail_run {u : ℕ} (x y : BitVec u) (m : ℕ) (hm : m ≤ u) (s : Bank u)
    (hc : s ⟨u-m,by omega⟩ = BitVec.carry (u-m) x y false)
    (hz : ∀ j : Fin (u+1), u-m < j.val → s j = false) :
    ∃ z, run (tail u m hm) y (x,s) = (z,s) ∧
      ∀ j : Fin u, z.getLsbD j.val =
        if j.val < u-m then x.getLsbD j.val else (x+y).getLsbD j.val := by
  induction m generalizing s with
  | zero => exact ⟨x,rfl,fun j => by simp [j.isLt]⟩
  | succ k ih =>
    let i : Fin u := ⟨u-(k+1),by omega⟩
    have ei : i.val + 1 = u-k := by dsimp [i]; omega
    change s i.castSucc = BitVec.carry i.val x y false at hc
    let t := ((Gate.carry i).act y (x,s)).2
    have hd : t ⟨u-k,by omega⟩ = BitVec.carry (u-k) x y false := by
      have he : (⟨u-k,by omega⟩ : Fin (u+1)) = i.succ := Fin.ext ei.symm
      rw [he,← ei,BitVec.carry_succ]
      have hs := hz i.succ (by simp [i])
      simp [t,Gate.act,hs,hc]
    have ht (j : Fin (u+1)) (hj : u-k < j.val) : t j = false := by
      have hne : j ≠ i.succ := by
        intro he
        subst j
        simp only [Fin.val_succ] at hj
        omega
      simp only [t,Gate.act,Function.update_of_ne hne]
      exact hz j (by omega)
    obtain ⟨z,hr,he⟩ := ih (by omega) t hd ht
    have hi : z.getLsbD i.val = x.getLsbD i.val := by
      rw [he,ite_eq_left (by omega)]
    have hs : (Gate.carry i).act y (z,t) = (z,s) := by
      have h : (z,t) = (Gate.carry i).act y (z,s) := by
        simp only [Gate.act,t,hi]
      rw [h,Gate.act_involutive]
    refine ⟨((Gate.sum i).act y (z,s)).1,?_,?_⟩
    · rw [tail,run_append,run_append]
      change (Gate.sum i).act y ((Gate.carry i).act y (run (tail u k _) y (x,t))) = _
      rw [hr,hs]
      rfl
    · intro j
      rw [sum_bit]
      change _ = if j.val < i.val then _ else _
      by_cases hj : i.val = j.val
      · have : j = i := Fin.ext hj.symm
        subst j
        rw [hi,hc,BitVec.getLsbD_add i.isLt]
        simp
      · have hl : j.val < u-k ↔ j.val < i.val := by omega
        simp only [he,hl,decide_eq_false hj,Bool.false_and,Bool.xor_false]

theorem run_gates {u : ℕ} (x y : BitVec u) :
    run (gates u) y (x,fun _ => false) = (x+y,fun _ => false) := by
  obtain ⟨z,hr,hz⟩ := tail_run x y u le_rfl (fun _ => false) (by simp) (fun _ _ => rfl)
  have he : z = x+y := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j hj
    simpa using hz ⟨j,hj⟩
  exact hr.trans (by rw [he])

end PathPrinting.SeedWalk.Ladder
