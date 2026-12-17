module

public import PathPrinting.ArborGateBank

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 65536

variable {n u p q r l d : ℕ} {M G Z R : Type}

def packetPlace (M G : Type) (u p q d r l : ℕ) :
    Place (Fin d) (ParseRail u p q) Unit (Rack M G u p q d r l) :=
  ⟨fun j => .inr (.inr (.inl j)),
    fun _ _ e => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj e)),
    fun i => .work (.inl (.inl (.inl i))),by intros; simp⟩

theorem packet_fits (b : Bool) (x v : Word d) (ys : Replies r l)
    (z : Selector.Label u p) (a : Bits M) (t : Bits G) :
    (packetPlace M G u p q d r l).Fits x (single b)
      (fun w => glue (bayBank _ _ _ ((x,v),ys)) (glue (selectBank _ _ z) (glue w (glue a t)))) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro w w' (j | j | j | j) h
  · rfl
  · rfl
  · exact (h j rfl).elim
  · rfl

def packetCode (M G : Type) (h : n ≤ 2^u) (s : Fin n) (p q r l : ℕ) :
    List (Gate Unit (Rack M G u p q (u+1+(p+q)) r l)) :=
  (Ingress.code u p q n).map fun g =>
    (parseGate (joined (indexLabel h) p (s,0)) g).mount (packetPlace _ _ _ _ _ _ _ _)

theorem packet_script [DecidableEq M] [DecidableEq G] (e : Z ≃ Bits M) (f : R ≃ Bits G)
    (h : n ≤ 2^u) (s : Fin n) (p q r l : ℕ) :
    Deck.script (rack u p q (u+1+(p+q)) r l e f) (Deck.bits (packetCode M G h s p q r l)) =
      Ingress.parseSteps h s p q Z R r l := by
  unfold packetCode Ingress.parseSteps Ingress.actions
  apply Deck.compile
  rintro g b ⟨⟨⟨x,v⟩,ys⟩,z,w,a,t⟩
  let home := joined (indexLabel h) p (s,0)
  let k := fun w => glue (bayBank _ _ _ ((x,v),ys))
    (glue (selectBank _ _ z) (glue (J := ParseRail u p q) w (glue (e a) (f t))))
  exact ((packet_fits b x v ys z (e a) (f t)).act (parseGate home g) (parseBank _ _ _ w)).trans
    (congrArg k (parse_act home x g w))

theorem packet_length (M G : Type) (h : n ≤ 2^u) (s : Fin n) (p q r l : ℕ) :
    (packetCode M G h s p q r l).length ≤ 11*u+7*p+4*q+13 := by
  rw [packetCode,List.length_map]
  exact Ingress.code_length _ _ _ _

end PathPrinting.Physical.LocalBit
