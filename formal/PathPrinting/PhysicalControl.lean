module

public import PathPrinting.MoveOracle
public import PathPrinting.RawWalk

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {V A : Type} {p q r l d : ℕ} (B : Adapter V A p r l)
  (enc : V × Loc p q ↪ Word d) (s : V) (retain : V → V → Bool)

theorem Adapter.batch_off (O : A → Word r) :
    (B.batch enc s retain false).run O = Equiv.refl _ := by
  have hc : (B.batch enc s retain false).copy = Equiv.refl _ := by
    ext z : 1
    change ((z.1.1,xorWord z.1.2 (zero d)),z.2) = z
    rw [xor_clear]
  ext z : 1
  let g := (B.batch enc s retain false).lead O
  let f := (B.batch enc s retain false).sweep O (List.finRange l)
  change (g.trans f).symm ((B.batch enc s retain false).copy ((g.trans f) z)) = z
  rw [hc,Equiv.refl_apply,Equiv.symm_apply_apply]

theorem Adapter.move_off (O : A → Word r) :
    B.move O enc s retain false = Equiv.refl _ := by
  ext z : 1
  simp only [move,batch_off,Equiv.trans_apply,Equiv.refl_apply]
  rfl

namespace Head

def shift : Head V p d → Family A (Bay d r l) r
  | .idle => fun _ _ => Equiv.refl _
  | .live e _ _ k => fun O b => B.move O e s k b

def fetch : Head V p d → Family A (Bay d r l) r
  | .idle => fun _ _ => Equiv.refl _
  | .live e _ _ k => fun O b => (B.batch e s k b).run O

def active : Head V p d → ℕ
  | .idle => 0
  | .live .. => 1

def firstHalf (on : Bool) : Head V p d → Field d r l → Field d r l
  | .idle => id
  | .live e T _ _ => fun v =>
    if on then waveMap (padMap (ready d r l)
      (padMap (clean e) (vertexMap _ _ T))) v else v

def lastSign (on : Bool) : Head V p d → Bay d r l → Bool
  | .idle => fun _ => true
  | .live _ _ pin _ => fun z => !on || pin z.1.1

def finish : Head V p d → Word d → Word d → Option (Sym2 V)
  | .idle => fun _ _ => none
  | .live e _ _ _ => endpoints e

variable (H : Head V p d) (home : A)

theorem shift_cost : Computes home (H.active*(4*(l+1))) (H.active*(8*(l+1)+3))
    (H.shift B s) := by
  cases H with
  | idle => simp only [active,zero_mul]; exact Computes.skip home
  | live e _ _ k =>
    simp only [active,one_mul]
    exact B.move_network e s k home

theorem fetch_cost : Computes home (H.active*(2*(l+1))) (H.active*(4*(l+1)+1))
    (H.fetch B s) := by
  cases H with
  | idle => simp only [active,zero_mul]; exact Computes.skip home
  | live e _ _ k =>
    simp only [active,one_mul]
    exact B.batch_network e s k home

/-- Local vertex rotations and phases surround one common controlled
permutation. The disabled identity holds even with dirty answer wires. -/
theorem controlled (O : A → Word r) (on : Bool) (x : Field d r l) :
    waveMap (phased (H.shift B s O on) (H.lastSign on)) (H.firstHalf on x) =
      if on then H.step B O s x else x := by
  cases H with
  | idle =>
    cases on <;> rfl
  | live e T pin k =>
    cases on
    · simp only [shift,B.move_off]
      rfl
    · rfl

theorem output (O : A → Word r) (x : Word d) :
    H.emit B O s x = H.finish x ((H.fetch B s O true (ready d r l (x,zero d))).1.2) := by
  cases H <;> rfl

end Head
end PathPrinting.Physical
