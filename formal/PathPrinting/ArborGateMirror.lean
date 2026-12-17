module

public import PathPrinting.ArborGateBlank

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {d : ℕ}

def differenceGate (i : Fin d) : Gate (Fin d ⊕ Fin d) (Fin d) :=
  Gate.binary i (.input (.inl i)) (.input (.inr i)) (· ^^ ·) (by simp) (by simp)

def differenceCode (d : ℕ) : List (Gate (Fin d ⊕ Fin d) (Fin d)) :=
  (List.finRange d).map differenceGate

theorem differenceCode_length (d : ℕ) : (differenceCode d).length = d := by
  simp [differenceCode]

private theorem run_differenceBits (x y z : Word d) (is : List (Fin d))
    (h : is.Nodup) (j : Fin d) :
    run (glue x y) (is.map differenceGate) z j =
      if j ∈ is then z j ^^ (x j ^^ y j) else z j := by
  induction is generalizing z with
  | nil => simp [run, Blocks.Triad.sweep]
  | cons i is ih =>
    change run (glue x y) (is.map differenceGate) ((differenceGate i).act (glue x y) z) j = _
    rw [ih _ (List.nodup_cons.mp h).2, differenceGate, Gate.binary_act]
    by_cases hj : j = i
    · subst j
      simp [Source.get, glue, (List.nodup_cons.mp h).1]
    · simp [hj]

/-- Every target is XOR-updated exactly once, with both input words read-only. -/
theorem run_differenceCode (x y z : Word d) :
    run (glue x y) (differenceCode d) z = xorWord z (xorWord x y) := by
  funext j
  simpa [differenceCode, xorWord] using
    (run_differenceBits x y z (List.finRange d) (List.nodup_finRange d) j)

def difference (x y : Word d) : Word d :=
  let e := Function.Embedding.refl (Fin d)
  bitsAt e (fileRun e (glue x y) (differenceCode d) (Vector.replicate d false))

theorem difference_eq (x y : Word d) : difference x y = xorWord x y := by
  rw [difference,fileRun_eq,run_differenceCode]
  funext j
  simp [bitsAt,xorWord]

end PathPrinting.Physical.LocalBit
