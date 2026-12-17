module

public import PathPrinting.ArborFields
public import PathPrinting.ArborFallback
public import PathPrinting.ArborDecode

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p q : ℕ}

abbrev Bank (u p q : ℕ) :=
  Selector.Label (p+q) 0 × Emit.Label u p × Word (1+(u+p))

def blank (q : ℕ) (v : Word (1+(u+p))) : Bank u p q :=
  (Selector.blank (zero _),Emit.blank (zero _),v)

inductive Gate (u p q : ℕ) where
  | test (g : Selector.Gate (p+q) 0)
  | copy (g : Emit.Gate u p)
  | choose (i : Fin (1+(u+p)))

def Fields.probe (z : Fields u p q) : Selector.Input (p+q) 0 :=
  (z.slot,true,zero _,zero _)

def Gate.act (z : Fields u p q) (home : Word (u+p)) : Gate u p q → Bank u p q → Bank u p q
  | .test g, (a,b,t) => (g.act (zero _) z.probe a,b,t)
  | .copy g, (a,b,t) => (a,g.act (z.input a.1.2) b,t)
  | .choose i, (a,b,t) => (a,b,put i home b.2.2 t)

theorem Gate.inv (z : Fields u p q) (home : Word (u+p)) (g : Gate u p q) :
    Function.Involutive (g.act z home) := by
  rintro ⟨a,b,t⟩
  cases g with
  | test g => exact Prod.ext (g.act_involutive _ _ a) rfl
  | copy g => exact Prod.ext rfl (Prod.ext (g.involutive _ b) rfl)
  | choose i => exact Prod.ext rfl (Prod.ext rfl (put_involutive i _ _ t))

abbrev Code (u p q : ℕ) := List (Gate u p q)

def run (z : Fields u p q) (home : Word (u+p)) (c : Code u p q) (w : Bank u p q) :=
  c.foldl (fun w g => g.act z home w) w

section
variable (z : Fields u p q) (home : Word (u+p))

private theorem run_append (c d : Code u p q) (w : Bank u p q) :
    run z home (c++d) w = run z home d (run z home c w) := List.foldl_append

theorem undo (c : Code u p q) (w : Bank u p q) :
    run z home c.reverse (run z home c w) = w := by
  induction c generalizing w with
  | nil => rfl
  | cons g c ih =>
    rw [List.reverse_cons,run_append]
    exact (congrArg (g.act z home) (ih (g.act z home w))).trans (g.inv z home w)

private theorem run_test (c : Selector.Code (p+q) 0) (a : Selector.Label (p+q) 0)
    (b : Emit.Label u p) (t : Word (1+(u+p))) :
    run z home (c.map Gate.test) (a,b,t) = (c.run (zero _) z.probe a,b,t) := by
  induction c generalizing a with
  | nil => rfl
  | cons g c ih => exact ih (g.act (zero _) z.probe a)

private theorem run_copy (c : Emit.Code u p) (a : Selector.Label (p+q) 0)
    (b : Emit.Label u p) (t : Word (1+(u+p))) :
    run z home (c.map Gate.copy) (a,b,t) = (a,Emit.run (z.input a.1.2) c b,t) := by
  induction c generalizing b with
  | nil => rfl
  | cons g c ih => exact ih (g.act (z.input a.1.2) b)

private theorem run_choose (is : List (Fin (1+(u+p)))) (a : Selector.Label (p+q) 0)
    (b : Emit.Label u p) (t : Word (1+(u+p))) :
    run z home (is.map Gate.choose) (a,b,t) =
      (a,b,is.foldl (fun v i => put i home b.2.2 v) t) := by
  induction is generalizing t with
  | nil => rfl
  | cons i is ih => exact ih (put i home b.2.2 t)

end

def check (u p q n : ℕ) : Code u p q :=
  (Selector.compare (p+q) 0 (2^p)).map Gate.test ++ (Emit.code u p n).map Gate.copy

def code (u p q n : ℕ) : Code u p q :=
  check u p q n ++ (List.finRange (1+(u+p))).map Gate.choose ++ (check u p q n).reverse

variable (h : n ≤ 2^u) (p q : ℕ) (s : Fin n) (x : Word (u+1+(p+q)))

private theorem check_run (home : Word (u+p)) (t : Word (1+(u+p))) :
    run (fields u p q x) home (check u p q n) (blank q t) =
      (((zero _,decide ((fields u p q x).slot.val < 2^p)),Switch.blank (zero _) (zero _)),
        Emit.blank (flagged (joined (indexLabel h) p) (read h p q x)),t) := by
  have hp : (2:ℕ)^p ≤ 2^(p+q) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [check,run_append,blank,run_test,Selector.blank,Selector.compare_run hp,run_copy,
    Emit.code_run h,Emit.clear_left]
  exact Prod.ext rfl (Prod.ext (congrArg (fun y =>
    Emit.blank (flagged (joined (indexLabel h) p) y)) (input_eq h p q x)) rfl)

/-- Forwarding is unconditional. A malformed or auxiliary input gives
the fallback address with validity bit zero, even when p or q is zero. -/
def packet : Word (1+(u+p)) :=
  SeedWalk.joinDigits 1 (u+p) (fun _ => (read h p q x).isSome,
    joined (indexLabel h) p (busRequest h p q s x))

theorem code_run (t : Word (1+(u+p))) :
    run (fields u p q x) (joined (indexLabel h) p (s,0)) (code u p q n) (blank q t) =
      blank (u := u) (p := p) q (xorWord t (packet h p q s x)) := by
  let home := joined (indexLabel h) p (s,0)
  have he := undo (fields u p q x) home (check u p q n)
    (blank (u := u) (p := p) q (xorWord t (packet h p q s x)))
  rw [check_run h] at he
  rw [code,run_append,run_append,check_run h,run_choose,put_run]
  change run _ _ _ (_,_,xorWord t (fallback home
    (flagged (joined (indexLabel h) p) (read h p q x)))) = _
  rw [show fallback home (flagged (joined (indexLabel h) p) (read h p q x)) =
    packet h p q s x by unfold packet home; rw [fallback_eq,request_eq]]
  exact he

theorem code_length (u p q n : ℕ) : (code u p q n).length ≤ 11*u+7*p+4*q+13 := by
  have h₁ := Selector.compare_length_le (p+q) 0 (2^p)
  have h₂ := Emit.code_length u p n
  simp only [code,check,List.length_reverse,List.length_append,List.length_map,List.length_finRange]
  omega

theorem card_bank (u p q : ℕ) : Fintype.card (Bank u p q) = 2^(6*u+9*p+4*q+11) := by
  unfold Bank
  rw [Fintype.card_prod,Selector.card_label,Fintype.card_prod,Emit.card_label]
  simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_add]
  congr 1
  ring

end PathPrinting.Physical.Ingress
