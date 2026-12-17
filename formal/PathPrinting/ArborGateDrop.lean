module

public import PathPrinting.ArborGateBank
public import PathPrinting.ArborGateStamp

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest

set_option synthInstance.maxSize 65536

def guardPins (N a : ℕ) : Fin 3 → GuardRail N a :=
  ![.inr (.inl (.inr (.inr (.inr ())))),
    .inr (.inr (.inl (.inr ()))),.inr (.inr (.inr (.inr ())))]

variable {N a n p r l q : ℕ} {M Z A T : Type} [DecidableEq M]
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z}
  {L : Ingress.Leads P C} (H : Harness L M)
local notation "u" => Nat.clog 2 N
local notation "d" => (u+1+(p+q))
local notation "rails" => Rack M (GuardRail N a) u p q d r l

/-- The displaced selector flag and the destination word are the only
write targets. The flag may be entangled with the rest of the register. -/
def dropTarget : Unit ⊕ Fin d → rails
  | .inl _ => .inr (.inl (.inl (.inr ())))
  | .inr i => .inl (.inl (.inr i))

def Harness.dropSource : StampIn u p q → Source Unit rails
  | .inl _ => .input ()
  | .inr (.inl i) => .work (.inl (.inl (.inl i)))
  | .inr (.inr (.inl i)) => .work (.inr (.inr (.inl (.inr (.inr i)))))
  | .inr (.inr (.inr (.inl i))) => .work (.inr (.inr (.inr (.inl (H.pin i)))))
  | .inr (.inr (.inr (.inr i))) => .work (.inr (.inr (.inr (.inr (guardPins N a i)))))

def Harness.dropPlace (a q : ℕ) :
    Place (StampIn u p q) (Unit ⊕ Fin (u+1+(p+q))) Unit
      (Rack M (GuardRail N a) u p q (u+1+(p+q)) r l) :=
  ⟨dropTarget,by rintro (⟨⟩|i) (⟨⟩|j) <;> simp [dropTarget],H.dropSource,by
    rintro (i|i|i|i|i) (j|j) <;> simp [Harness.dropSource,dropTarget]⟩

def Harness.repack (x : Word d) (ys : Replies r l) (z : Selector.Label u p)
    (w : Ingress.Bank u p q) (v : Z) (t : Screen.Store N a)
    (k : Bits (Unit ⊕ Fin d)) : Bits rails :=
  rack u p q d r l H.bank (guardBank N a)
    (((x,k ∘ Sum.inr),ys),((z.1.1,k (.inl ())),z.2),w,v,t)

theorem Harness.drop_fits (on : Bool) (x : Word d) (ys : Replies r l)
    (z : Selector.Label u p) (w : Ingress.Bank u p q) (v : Z) (t : Screen.Store N a) :
    (H.dropPlace a q).Fits (stampIn on x w.2.2 (C.peek v) (guardBank N a t ∘ guardPins N a))
      (single on) (H.repack x ys z w v t) := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i|i|i|i) k
    · rfl
    · rfl
    · rfl
    · exact H.read v i
    · rfl
  · rintro k (⟨⟩|i) <;> rfl
  · rintro k k' (((i|i)|i)|((i|⟨⟩)|i)|i) hj
    · rfl
    · exact (hj (.inr i) rfl).elim
    · rfl
    · rfl
    · exact (hj (.inl ()) rfl).elim
    · rfl
    · rfl

def Harness.delivery (a q : ℕ) :=
  (stampCode u p q).map (Gate.mount (H.dropPlace a q))

theorem Harness.delivery_length (a q : ℕ) :
    (H.delivery a q).length = 3*(u+1+(p+q))+2 := by
  rw [delivery,List.length_map,stamp_length_exact]

theorem Harness.delivery_eval {k : ℕ} (hu : 0 < u) (f : CutFields N (a+5) k)
    (O : Ingress.Socket Z (Screen.Store N a) u p q → Word r) (on : Bool) :
    (Deck.script (rack u p q d r l H.bank (guardBank N a)) (Deck.bits (H.delivery a q))).eval O on =
      (Ingress.stamp (Selector.Label u p) r l (Ingress.bitSource C (Screen.guard hu f) q)).eval O on := by
  apply Equiv.ext
  rintro ⟨⟨⟨x,y⟩,ys⟩,z,w,v,t⟩
  apply (rack u p q d r l H.bank (guardBank N a)).injective
  rw [Deck.bits_eval,Ingress.stamp_eval]
  have hr := (H.drop_fits on x ys z w v t).program (stampCode u p q) (glue (single z.1.2) y)
  rw [stamp_run] at hr
  exact hr

end PathPrinting.Physical.LocalBit
