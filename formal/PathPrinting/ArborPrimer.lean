module

public import PathPrinting.ArborGuarded

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Primer

variable {d : ℕ}

inductive Gate (d : ℕ) where
  | h
  | sign (neg : Bool)
  | write (i : Fin d) (a b : Bool)
  | clear (i : Fin d) (r : Bool)

def Gate.act : Gate d → (Bool × Word d → ℝ) → Bool × Word d → ℝ
  | .h => coinH
  | .sign neg => markCoin neg
  | .write i a b => Ripple.permute (loadGate (fun c _ => if c then b else a) i)
  | .clear i r => Ripple.permute (Physical.clear i r)

def program : PinProgram d → List (Gate d)
  | .single w => (List.finRange d).map (fun i => .write i (w i) (w i))
  | .pair a i neg =>
    .h :: .sign neg ::
      ((List.finRange d).map (fun j => .write j (a false j) (a true j)) ++ [.clear i (a false i)])

private theorem fold_writes (a : Bool → Word d) (l : List (Fin d)) (x : Bool × Word d → ℝ) :
    (l.map (fun i => Gate.write i (a false i) (a true i))).foldl (fun x g => g.act x) x =
      Ripple.permute ((l.map (loadGate a)).foldr Equiv.trans (Equiv.refl _)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : loadGate (fun c _ => if c then a true i else a false i) i = loadGate a i := by
      apply Equiv.ext
      rintro ⟨c,w⟩
      cases c <;> rfl
    simp only [List.map_cons, List.foldl_cons, List.foldr_cons, Ripple.permute_trans]
    rw [Gate.act, h, ih]

theorem program_run (P : PinProgram d) :
    (program P).foldl (fun x g => g.act x) (blank d) = P.run := by
  cases P with
  | single w => exact fold_writes (fun _ => w) (List.finRange d) (blank d)
  | pair a i neg =>
    simp only [program, PinProgram.run, List.foldl_cons, List.foldl_append, List.foldl_nil,
      fold_writes, loadPair, Ripple.permute_trans]
    rfl

theorem program_length (P : PinProgram d) : (program P).length = P.price := by
  cases P <;> simp [program, PinProgram.price, loaderGates_length]

private def gateEquiv (d : ℕ) :
    Gate d ≃ Unit ⊕ Bool ⊕ (Fin d × Bool × Bool) ⊕ (Fin d × Bool) where
  toFun
    | .h => .inl ()
    | .sign neg => .inr (.inl neg)
    | .write i a b => .inr (.inr (.inl (i,a,b)))
    | .clear i r => .inr (.inr (.inr (i,r)))
  invFun
    | .inl () => .h
    | .inr (.inl neg) => .sign neg
    | .inr (.inr (.inl (i,a,b))) => .write i a b
    | .inr (.inr (.inr (i,r))) => .clear i r
  left_inv g := by cases g <;> rfl
  right_inv := by
    rintro (⟨⟩ | neg | ⟨i,a,b⟩ | ⟨i,r⟩) <;> rfl

@[no_expose] instance : Fintype (Gate d) :=
  Fintype.ofEquiv _ (gateEquiv d).symm

theorem gate_card (d : ℕ) : Fintype.card (Gate d) = 3+6*d := by
  rw [Fintype.card_congr (gateEquiv d)]
  simp
  omega

end PathPrinting.Physical.Primer
