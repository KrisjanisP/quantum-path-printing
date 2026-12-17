module

public import PathPrinting.ArborGateBank
public import PathPrinting.ArborHomeXor

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 4096

def resetPlace (M G : Type) (u p q d r l : ℕ) : Place Unit (Fin (u+p)) Unit (Rack M G u p q d r l) :=
  ⟨fun i => .inr (.inl (.inr (.inr (.inl i)))),
    fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h)))),
    Source.input, by intros; simp⟩

def resetBit (M G : Type) (u p q d r l : ℕ) (i : Fin (u+p)) : Gate Unit (Rack M G u p q d r l) :=
  (Gate.unary i .low (fun _ => true) (by simp)).mount (resetPlace M G u p q d r l)

/-- Each selected address bit gets one unconditional NOT. -/
def resetCode (M G : Type) (u p q d r l : ℕ) (key : Word (u+p)) :
    List (Gate Unit (Rack M G u p q d r l)) :=
  (Ingress.AddressReset.gates key).map (resetBit M G u p q d r l)

theorem reset_length (M G : Type) (u p q d r l : ℕ) (key : Word (u+p)) :
    (resetCode M G u p q d r l key).length = (Ingress.AddressReset.gates key).length :=
  List.length_map _

variable {Z M R G : Type} [DecidableEq M] [DecidableEq G] {u p q d r l : ℕ}

private theorem resetBit_act (e : Z ≃ Bits M) (f : R ≃ Bits G) (b : Bool)
    (i : Fin (u+p)) (v : Bay d r l) (c : Switch.Temp u) (x y : Word (u+p))
    (s : Switch.Temp (u+p)) (w : Ingress.Bank u p q) (a : Z) (t : R) :
    (resetBit M G u p q d r l i).act (single b) (rack u p q d r l e f (v,(c,x,y,s),w,a,t)) =
      rack u p q d r l e f (v,(c,x,Ingress.AddressReset.flip i y,s),w,a,t) := by
  change Function.update
    (glue (bayBank d r l v)
      (glue (glue (rail u c) (glue x (glue y (rail (u+p) s))))
        (glue (parseBank u p q w) (glue (e a) (f t)))))
    (.inr (.inl (.inr (.inr (.inl i))))) (y i ^^ true) = _
  rw [glue_update_right, glue_update_left, glue_update_right, glue_update_right,
    glue_update_left, Bool.xor_true]
  rfl

private theorem reset_run (e : Z ≃ Bits M) (f : R ≃ Bits G) (b : Bool)
    (is : List (Fin (u+p))) (v : Bay d r l) (c : Switch.Temp u) (x y : Word (u+p))
    (s : Switch.Temp (u+p)) (w : Ingress.Bank u p q) (a : Z) (t : R) :
    run (single b) (is.map (resetBit M G u p q d r l))
      (rack u p q d r l e f (v,(c,x,y,s),w,a,t)) =
      rack u p q d r l e f (v,(c,x,is.foldl (fun j i => Ingress.AddressReset.flip i j) y,s),w,a,t) := by
  induction is generalizing y with
  | nil => rfl
  | cons i is ih =>
    change run (single b) (is.map (resetBit M G u p q d r l))
      ((resetBit M G u p q d r l i).act (single b)
        (rack u p q d r l e f (v,(c,x,y,s),w,a,t))) = _
    rw [resetBit_act]
    exact ih _

theorem reset_eval (e : Z ≃ Bits M) (f : R ≃ Bits G)
    (O : Ingress.Socket Z R u p q → Word r) (b : Bool) (key : Word (u+p)) :
    (Deck.script (rack u p q d r l e f) (Deck.bits (resetCode M G u p q d r l key))).eval O b =
      Equiv.prodCongr (Equiv.refl (Bay d r l)) (Ingress.AddressReset.socketXor key) := by
  apply Equiv.ext
  rintro ⟨v,⟨c,x,y,s⟩,w,a,t⟩
  apply (rack u p q d r l e f).injective
  rw [Deck.bits_eval, resetCode, reset_run]
  rfl

end PathPrinting.Physical.LocalBit
