module

public import PathPrinting.ArborCases

@[expose] public section
namespace PathPrinting.Physical.Emit

variable {n u p : ℕ}

/-- Candidate vertex bits, two validity wires, and reciprocal port bits.
All four inputs are read only. -/
structure Input (u p : ℕ) where
  vertex : Fin (2^u)
  lead : Bool
  back : Bool
  port : Fin (2^p)

def Input.query (x : Input u p) : Selector.Input u p :=
  (x.vertex,x.lead,zero u,digits p x.port)

def Input.answer (n : ℕ) (x : Input u p) : Option (Request (Fin n) p) :=
  if h : x.vertex.val < n then
    if x.lead && x.back then some (⟨x.vertex.val,h⟩,x.port) else none
  else none

/-- Each bit here is a fixed tap or constant, even for an invalid candidate. -/
def Input.bit (x : Input u p) : Word (1+(u+p)) :=
  Fin.append (fun _ : Fin 1 => true) (Fin.append (digits u x.vertex) (digits p x.port))

def Input.live (n : ℕ) (x : Input u p) :=
  x.lead && x.back && decide (x.vertex.val < n)

theorem Input.word (h : n ≤ 2^u) (x : Input u p) :
    (fun i => x.live n && x.bit i) =
      flagged (joined (indexLabel h) p) (x.answer n) := by
  have zero_append : Fin.append (fun _ : Fin 1 => false) (zero (u+p)) = zero (1+(u+p)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [zero]
  by_cases hv : x.vertex.val < n <;> by_cases he : (x.lead && x.back) = true
  · simp only [live,he,hv,decide_true,Bool.and_self,Bool.true_and,answer,dite_true,ite_true]
    rfl
  all_goals
    change _ = (flagged (joined (indexLabel h) p)) _
    have hz : x.live n = false := by simp [live,hv,he]
    have ha : x.answer n = none := by simp [answer,hv,he]
    rw [ha]
    simp only [hz,Bool.false_and]
    exact zero_append.symm

abbrev Label (u p : ℕ) := Selector.Label u p × Bool × Word (1+(u+p))
def blank (v : Word (1+(u+p))) : Label u p :=
  (Selector.blank (zero _),false,v)

inductive Gate (u p : ℕ)
  | test (g : Selector.Gate u p)
  | permit
  | put (i : Fin (1+(u+p)))

def Gate.act (x : Input u p) : Gate u p → Label u p → Label u p
  | .test g, (c,t,v) => (g.act (zero _) x.query c,t,v)
  | .permit, (c,t,v) => (c,t ^^ (x.lead && x.back && c.1.2),v)
  | .put i, (c,t,v) => (c,t,Function.update v i (v i ^^ (t && x.bit i)))

theorem Gate.involutive (x : Input u p) (g : Gate u p) : Function.Involutive (g.act x) := by
  rintro ⟨c,t,v⟩
  cases g with
  | test g =>
    exact Prod.ext (g.act_involutive (zero _) x.query c) rfl
  | permit => simp [act]
  | put i =>
    simp only [act,Function.update_self]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]

abbrev Code (u p : ℕ) := List (Gate u p)

def run (x : Input u p) (c : Code u p) (z : Label u p) :=
  c.foldl (fun w g => g.act x w) z

private theorem run_append (x : Input u p) (c d : Code u p) (z : Label u p) :
    run x (c++d) z = run x d (run x c z) := List.foldl_append

theorem undo (x : Input u p) (c : Code u p) (z : Label u p) :
    run x c.reverse (run x c z) = z := by
  induction c generalizing z with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons,run_append]
    exact (congrArg (g.act x) (ih (g.act x z))).trans (g.involutive x z)

def perm (x : Input u p) (c : Code u p) : Equiv.Perm (Label u p) where
  toFun := run x c
  invFun := run x c.reverse
  left_inv := undo x c
  right_inv z := by simpa using undo x c.reverse z

private theorem run_test (x : Input u p) (s : Selector.Code u p)
    (c : Selector.Label u p) (t : Bool) (v : Word (1+(u+p))) :
    run x (s.map Gate.test) (c,t,v) = (s.run (zero _) x.query c,t,v) := by
  induction s generalizing c with
  | nil => rfl
  | cons g s ih => exact ih (g.act (zero _) x.query c)

private theorem run_put (x : Input u p) (is : List (Fin (1+(u+p)))) (hi : is.Nodup)
    (c : Selector.Label u p) (t : Bool) (v : Word (1+(u+p))) :
    run x (is.map Gate.put) (c,t,v) =
      (c,t,fun i => v i ^^ (if i ∈ is then t && x.bit i else false)) := by
  induction is generalizing v with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hi
    change run x (is.map Gate.put) (c,t,Function.update v i (v i ^^ (t && x.bit i))) = _
    rw [ih ht]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    by_cases hj : j = i
    · subst j; simp [hn]
    · simp [hj]

def check (u p n : ℕ) : Code u p :=
  (Selector.compare u p n).map Gate.test ++ [.permit]

def code (u p n : ℕ) : Code u p :=
  check u p n ++ (List.finRange (1+(u+p))).map Gate.put ++ (check u p n).reverse

private theorem run_check (h : n ≤ 2^u) (x : Input u p) (v : Word (1+(u+p))) :
    run x (check u p n) (blank v) =
      (((zero _,decide (x.vertex.val < n)),Switch.blank (zero _) (zero _)),x.live n,v) := by
  rw [check,run_append,blank,run_test,Selector.blank,Selector.compare_run h]
  simp only [run,List.foldl_cons,List.foldl_nil,Gate.act,Bool.false_xor]
  rfl

theorem code_run (h : n ≤ 2^u) (x : Input u p) (v : Word (1+(u+p))) :
    run x (code u p n) (blank v) =
      blank (u := u) (p := p) (xorWord v (flagged (joined (indexLabel h) p) (x.answer n))) := by
  rw [code,run_append,run_append,run_check h,run_put _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,ite_true]
  rw [← x.word h]
  have hu := undo x (check u p n) (blank (u := u) (p := p)
    (xorWord v (fun i => x.live n && x.bit i)))
  rw [run_check h] at hu
  exact hu

theorem code_length (u p n : ℕ) : (code u p n).length ≤ 5*u+p+5 := by
  have := Selector.compare_length_le u p n
  simp only [code,check,List.length_reverse,List.length_append,List.length_map,
    List.length_finRange,List.length_cons,List.length_nil]
  omega

theorem card_label (u p : ℕ) : Fintype.card (Label u p) = 2^(5*u+4*p+6) := by
  unfold Label
  rw [Fintype.card_prod,Selector.card_label,Fintype.card_prod,Fintype.card_bool]
  simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← pow_succ',← pow_add]
  congr 1
  ring

end PathPrinting.Physical.Emit
