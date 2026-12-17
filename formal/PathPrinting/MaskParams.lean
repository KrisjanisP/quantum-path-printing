module

public import PathPrinting.MaskPins
public import PathPrinting.MaskEdge
public import PathPrinting.MaskRound

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal Electrical

def up (x : ℕ) := 2^Nat.clog 2 x

theorem le_up (x : ℕ) : x ≤ up x := Nat.le_pow_clog (by decide) _

/-- Parameters fixed independently of the graph and of both tapes.
J is an upper distance estimate. t bounds the two loss exponents. -/
structure Grid where
  n : ℕ
  w : ℕ
  J : ℕ
  d : ℕ
  g : ℕ
  t : ℕ
  T : ℕ

namespace Grid
variable (c : Grid)

def r := rate c.d c.g
def ν := 2/(2:ℝ)^c.g
def δ := 2/(2:ℝ)^c.T
def a := allowance c.g c.T
def q := digits c.n c.d c.g c.T
def cap := 2^(c.d+1)*c.t
def A := slack (2*c.cap) c.a
def factor := up (1+c.cap*((c.A*64+4)*(3*c.w+1)*c.A))
def L := c.factor*c.J
def K := up ((c.w+1)*256)*c.L
def B := c.A + 16*(c.w+1)*c.factor
def U := 32*c.J
def V := 32*((5*c.w+3)*c.B)
def X := 2*c.U
def Y := c.X*(2*c.V)
def R := limit (2*c.cap) c.a c.w c.Y ((c.w+1)*(2*c.K))
def H := up (c.R+limit (2*c.cap) c.a c.w c.Y (c.L+c.R))

def plan (j l : ℕ) : Plan where
  j := j
  l := l
  m := Nat.clog 2 (2*c.cap+1)
  d := Nat.clog 2 c.n
  w := c.w
  N := height (2*c.cap) c.a c.w
  J := c.J
  L := c.L
  K := c.K
  H := c.H

structure Fits (c : Grid) : Prop where
  pos : 1 ≤ c.J
  binary : BinaryHeight c.J
  small : 4*(3*c.w+1) ≤ 2^c.d
  wide : c.d+1 ≤ c.g
  fine : 16*(2*c.cap) ≤ 2^c.g
  path : c.U ≤ 2^c.t
  fresh : c.V ≤ 2^c.t

theorem binary (h : BinaryHeight c.J) :
    BinaryHeight c.L ∧ BinaryHeight c.K ∧ BinaryHeight c.H := by
  have hl : BinaryHeight c.L := h.scale _
  exact ⟨hl,hl.scale _,⟨_,rfl⟩⟩

theorem short : c.J ≤ c.L := by
  have h : 0 < c.factor := by unfold factor up; positivity
  exact Nat.le_mul_of_pos_left _ h

theorem backup : (c.w+1)*(2*(128*c.L)) ≤ c.K := by
  unfold K
  apply le_trans _ (Nat.mul_le_mul_right _ (le_up _))
  exact le_of_eq (by ring)

theorem wide : c.R ≤ c.H :=
  (Nat.le_add_right _ _).trans (le_up _)

end Grid

theorem limit_mono {l i a w X d : ℕ} (h : i ≤ l) : limit i a w X d ≤ limit l a w X d := by
  unfold limit span slack
  gcongr

theorem height_mono {l i a w : ℕ} (h : i ≤ l) : height i a w ≤ height l a w := by
  unfold height width slack
  gcongr

end PathPrinting.Blocks.Thin
