module

public import PathPrinting.ArborGateBorrow
public import PathPrinting.ArborGateMask
public import PathPrinting.ArborStamp

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

abbrev StampIn (u p q : ℕ) :=
  Unit ⊕ Fin (u+1+(p+q)) ⊕ Fin (1+(u+p)) ⊕ Fin (1+(u+p)) ⊕ Fin 3

variable {u p q : ℕ}
local notation "d" => (u+1+(p+q))
local notation "w" => (1+(u+p))

def stampIn (on : Bool) (x : Word d) (a y : Word w) (t : Fin 3 → Bool) :
    Bits (StampIn u p q) :=
  glue (single on) (glue x (glue a (glue y t)))

/-- Select the reply bit routed to an output position, if it is not padding. -/
def stampPayloadIndex (i : Fin d) : Option (Fin w) :=
  Fin.addCases
    (Fin.addCases (fun j => some (Fin.natAdd 1 (Fin.castAdd p j))) (fun _ => none))
    (Fin.addCases (fun j => some (Fin.natAdd 1 (Fin.natAdd u j))) (fun _ => none)) i

def stampPayload (i : Fin d) : Source (StampIn u p q) (Unit ⊕ Fin d) :=
  (stampPayloadIndex i).elim .low fun j => .input (.inr (.inr (.inr (.inl j))))

private theorem stampPayload_safe (i : Fin d) (j : Unit ⊕ Fin d) :
    stampPayload i ≠ .work j := by
  unfold stampPayload
  cases stampPayloadIndex i <;> simp

private theorem stampPayload_get (on : Bool) (x : Word d) (a y : Word w)
    (t : Fin 3 → Bool) (i : Fin d) (z : Bits (Unit ⊕ Fin d)) :
    (stampPayload i).get (stampIn on x a y t) z = Ingress.payload u p q y i := by
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases <;>
      simp [stampPayload, stampPayloadIndex, Source.get, stampIn, glue, Ingress.payload,
        SeedWalk.joinDigits, zero]
  | right j =>
    induction j using Fin.addCases <;>
      simp [stampPayload, stampPayloadIndex, Source.get, stampIn, glue, Ingress.payload,
        SeedWalk.joinDigits, zero]

private def stampAccept (a y : Word w) (t : Fin 3 → Bool) : Bool :=
  Selector.flag a && Selector.flag y && (!t 0 && (t 1 || !t 2))

def stampBase (i : Fin d) : Gate (StampIn u p q) (Unit ⊕ Fin d) :=
  Gate.binary (.inr i) (.input (.inl ())) (.input (.inr (.inl i))) (· && ·)
    (by simp) (by simp)

def stampDelta (i : Fin d) : Gate (StampIn u p q) (Unit ⊕ Fin d) where
  dst := .inr i
  probe :=
    ⟨![.work (.inl ()), .input (.inl ()), .input (.inr (.inl i)), stampPayload i, .low],
      fun s => s 0 && (s 1 && (s 2 ^^ s 3))⟩
  safe k := by
    fin_cases k
    · simp
    · simp
    · simp
    · exact stampPayload_safe i _
    · simp

def stampFlip (u p q : ℕ) : Gate (StampIn u p q) (Unit ⊕ Fin (u+1+(p+q))) where
  dst := .inl ()
  probe :=
    ⟨![.input (.inr (.inr (.inl (Fin.castAdd (u+p) (0 : Fin 1))))),
       .input (.inr (.inr (.inr (.inl (Fin.castAdd (u+p) (0 : Fin 1)))))),
       .input (.inr (.inr (.inr (.inr 0)))),
       .input (.inr (.inr (.inr (.inr 1)))),
       .input (.inr (.inr (.inr (.inr 2))))],
      fun s => s 0 && s 1 && (!s 2 && (s 3 || !s 4))⟩
  safe k := by fin_cases k <;> simp

private theorem stampBase_act (on : Bool) (x : Word d) (a y : Word w)
    (t : Fin 3 → Bool) (b : Bool) (i : Fin d) (v : Word d) :
    (stampBase i).act (stampIn on x a y t) (glue (single b) v) =
      glue (single b) (Function.update v i (v i ^^ (on && x i))) := by
  rw [stampBase, Gate.binary_act]
  exact glue_update_right (single b) v i (v i ^^ (on && x i))

private theorem stampDelta_act (on : Bool) (x : Word d) (a y : Word w)
    (t : Fin 3 → Bool) (b : Bool) (i : Fin d) (v : Word d) :
    (stampDelta i).act (stampIn on x a y t) (glue (single b) v) =
      glue (single b)
        (Function.update v i (v i ^^ (b && (on && (x i ^^ Ingress.payload u p q y i))))) := by
  change Function.update (glue (single b) v) (.inr i)
    (v i ^^ (b && (on && (x i ^^ (stampPayload i).get (stampIn on x a y t)
      (glue (single b) v))))) = _
  rw [stampPayload_get, glue_update_right]

private theorem stampFlip_act (on : Bool) (x : Word d) (a y : Word w)
    (t : Fin 3 → Bool) (b : Bool) (v : Word d) :
    (stampFlip u p q).act (stampIn on x a y t) (glue (single b) v) =
      glue (single (b ^^ stampAccept a y t)) v := by
  change Function.update (glue (single b) v) (.inl ()) (b ^^ stampAccept a y t) = _
  rw [glue_update_left]
  apply congrArg (fun z => glue z v)
  funext ⟨⟩
  rw [Function.update_self]
  rfl

def stampCode (u p q : ℕ) : List (Gate (StampIn u p q) (Unit ⊕ Fin (u+1+(p+q)))) :=
  borrowCode stampBase stampDelta (stampFlip u p q)

theorem stamp_run (on : Bool) (x : Word d) (a y : Word w) (t : Fin 3 → Bool)
    (b : Bool) (v : Word d) :
    run (stampIn on x a y t) (stampCode u p q) (glue (single b) v) =
      glue (single b)
        (xorWord v (if on then Ingress.deliver u p q x a y (!t 0 && (t 1 || !t 2)) else zero d)) := by
  rw [stampCode, borrow_run (m := fun i => on && x i)
    (e := fun i => on && (x i ^^ Ingress.payload u p q y i))
    (a := stampAccept a y t) _ _ _ _ (stampBase_act on x a y t)
    (stampDelta_act on x a y t) (stampFlip_act on x a y t)]
  apply congrArg (fun f => glue (single b) (xorWord v f))
  funext i
  change ((on && x i) ^^ (stampAccept a y t && (on && (x i ^^ Ingress.payload u p q y i)))) =
    (if on then (if stampAccept a y t then Ingress.payload u p q y else x) else zero d) i
  cases on <;> cases stampAccept a y t <;> simp [zero]

theorem stamp_length_exact (u p q : ℕ) : (stampCode u p q).length = 3*(u+1+(p+q))+2 :=
  borrow_length _ _ _

theorem stamp_length (u p q : ℕ) : (stampCode u p q).length ≤ 5*(u+1+(p+q)) := by
  rw [stamp_length_exact]
  omega

end PathPrinting.Physical.LocalBit
