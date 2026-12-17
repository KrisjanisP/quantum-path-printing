module

public import PathPrinting.ArborGateBin

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {I : Type} {d : ℕ}

private theorem run_one (x : Bits I) (g : Gate I (Unit ⊕ Fin d))
    (z : Bits (Unit ⊕ Fin d)) : run x [g] z = g.act x z := rfl

private theorem run_bitList (x : Bits I) (g : Fin d → Gate I (Unit ⊕ Fin d))
    (b : Bool) (m : Word d)
    (h : ∀ i w, (g i).act x (glue (single b) w) =
      glue (single b) (Function.update w i (w i ^^ m i)))
    (is : List (Fin d)) (hn : is.Nodup) (v : Word d) :
    run x (is.map g) (glue (single b) v) =
      glue (single b) (fun k => v k ^^ (if k ∈ is then m k else false)) := by
  induction is generalizing v with
  | nil =>
    change glue (single b) v = _
    simp
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
    change run x (is.map g) ((g i).act x (glue (single b) v)) = _
    rw [h, ih ht]
    apply congrArg (glue (single b))
    funext k
    by_cases hk : k = i
    · subst k
      simp [hi]
    · simp [hk]

private theorem run_bitPass (x : Bits I) (g : Fin d → Gate I (Unit ⊕ Fin d))
    (b : Bool) (m : Word d)
    (h : ∀ i w, (g i).act x (glue (single b) w) =
      glue (single b) (Function.update w i (w i ^^ m i)))
    (v : Word d) :
    run x ((List.finRange d).map g) (glue (single b) v) =
      glue (single b) (xorWord v m) := by
  change _ = glue (single b) (fun k => v k ^^ m k)
  simpa only [List.mem_finRange, ite_true] using
    run_bitList x g b m h (List.finRange d) (List.nodup_finRange d) v

/-- Use the left bit as a dirty control and restore it after both delta passes. -/
def borrowCode (base delta : Fin d → Gate I (Unit ⊕ Fin d))
    (flip : Gate I (Unit ⊕ Fin d)) : List (Gate I (Unit ⊕ Fin d)) :=
  (List.finRange d).map base ++ (List.finRange d).map delta ++ [flip] ++
    (List.finRange d).map delta ++ [flip]

theorem borrow_length (base delta : Fin d → Gate I (Unit ⊕ Fin d))
    (flip : Gate I (Unit ⊕ Fin d)) : (borrowCode base delta flip).length = 3*d+2 := by
  simp [borrowCode]
  omega

theorem borrow_run (x : Bits I) (base delta : Fin d → Gate I (Unit ⊕ Fin d))
    (flip : Gate I (Unit ⊕ Fin d)) (m e : Word d) (a : Bool)
    (hbase : ∀ b i w, (base i).act x (glue (single b) w) =
      glue (single b) (Function.update w i (w i ^^ m i)))
    (hdelta : ∀ b i w, (delta i).act x (glue (single b) w) =
      glue (single b) (Function.update w i (w i ^^ (b && e i))))
    (hflip : ∀ b w, flip.act x (glue (single b) w) = glue (single (b ^^ a)) w)
    (b : Bool) (v : Word d) :
    run x (borrowCode base delta flip) (glue (single b) v) =
      glue (single b) (xorWord v (fun i => m i ^^ (a && e i))) := by
  simp only [borrowCode, run_append, run_one]
  rw [run_bitPass x base b m (hbase b),
    run_bitPass x delta b (fun i => b && e i) (hdelta b), hflip,
    run_bitPass x delta (b ^^ a) (fun i => (b ^^ a) && e i) (hdelta (b ^^ a)),
    hflip, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  apply congrArg (glue (single b))
  funext i
  change (((v i ^^ m i) ^^ (b && e i)) ^^ ((b ^^ a) && e i)) =
    (v i ^^ (m i ^^ (a && e i)))
  cases b <;> cases a <;> cases e i <;> cases m i <;> cases v i <;> rfl

end PathPrinting.Physical.LocalBit
