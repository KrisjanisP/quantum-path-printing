module

public import PathPrinting.InspectDial
public import PathPrinting.InspectNumbers
public import PathPrinting.InspectErrors
public import PathPrinting.InspectShape

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal Electrical SimpleGraph Balls Paid

/-- Parameters of one inspection. The choice of mask is shared by
all graphs and portals; every attempt gets its own fresh tape. -/
structure Sheet where
  w : ℕ
  H : ℕ
  h : ℕ

namespace Sheet
variable (c : Sheet) {n : ℕ}

def l := levels c.w c.H
def a := Thin.allowance (gap c.h) (32*c.h)
def A := Thin.slack c.l c.a
def K := Thin.up ((3*c.w+1)*c.A)
def B := (3*c.w+1)*(5*c.A)
def size (j : ℕ) := 2^(j+1)*c.K
def L := 2^c.l*c.K
def J := (c.w+1)*(2*c.H)
def d := c.h+c.h+c.h
def r := Thin.rate 1 (gap c.h)
def ν := 2/(2:ℝ)^gap c.h
def δ := 2/(2:ℝ)^(32*c.h)
def α (n : ℕ) := ((n*n:ℕ):ℝ)*(((3*c.w+1:ℕ):ℝ)*(c.l*c.δ))
def loss := (c.J:ℝ)*c.r^c.l
def risk (P : Settings) (n : ℕ) :=
  (c.l:ℝ)*n*((c.B:ℝ)*(c.B*((c.d+1:ℝ)*P.batchRisk)+(c.d+1:ℝ)*P.batchRisk))
def tape (n : ℕ) := c.l * width n c.h
abbrev Seed (n : ℕ) := Fin c.l → Fin (width n c.h) → Bool

structure Fits (c : Sheet) (n : ℕ) : Prop where
  wide : 8 ≤ c.h
  pins : n ≤ 2^c.h
  rank : c.w+1 ≤ 2^c.h
  pos : 1 ≤ c.H
  binary : BinaryHeight c.H
  depth : c.l ≤ c.h
  path : 128*((c.w+1)*c.H) ≤ 2^c.l

structure Station (c : Sheet) (n : ℕ) where
  mask : Thin.Mask n (width n c.h)
  law : Thin.Layer mask c.r c.ν c.δ c.a

theorem size_binary (j : ℕ) : BinaryHeight (c.size j) :=
  BinaryHeight.scale ⟨_,rfl⟩ (j+1)

theorem L_binary : BinaryHeight c.L := BinaryHeight.scale ⟨_,rfl⟩ c.l
theorem K_pos : 0 < c.K := by unfold K Thin.up; positivity
theorem size_pos (j : ℕ) : 1 ≤ c.size j := Nat.mul_pos (by positivity) c.K_pos

namespace Station
variable {c} (s : c.Station n)

def order (z : c.Seed n) : Deck (Fin n) := Thin.deck s.mask c.h c.h z
def cut (c : Sheet) (j : ℕ) := j*2^c.h*2^c.h

variable [NeZero n]

def chart (z : c.Seed n) : Chart (Fin n) where
  key := (s.order z).key
  cut := cut c
  budget := c.B
  d := c.d
  decode := unpack n c.h
  size := c.size

def machine (C : Dial (Fin n)) (D : SimpleGraph (Fin n)) (z : c.Seed n) :=
  (s.chart z).gauge C.P C.c D ((s.order z).graph D)

theorem keys (hf : c.Fits n) (z : c.Seed n) (E : SimpleGraph (Fin n)) :
    Kruskal.Fits E (s.order z).key c.d (unpack n c.h) :=
  Thin.deck_fits _ _ hf.pins _

end Station
end Sheet
end PathPrinting.Blocks.Inspection
