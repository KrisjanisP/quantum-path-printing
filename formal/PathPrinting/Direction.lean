module

public import PathPrinting.BucketGrid
public import PathPrinting.Label
public import PathPrinting.Payload

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Hash

/-- Vertex labels in the checkpoint component and its forward part. -/
structure Direction (r : ℕ) where
  V : Finset (Bits r)
  F : Finset (Bits r)
  c : Bits r → ℕ
  rank : Bits r ≃ Fin (2^r)

namespace Direction
variable {r L : ℕ} (T : Direction r)

def volume := gridMass T.V T.c
def forward := gridMass T.F T.c

structure Valid : Prop where
  bits : 0 < r
  subset : T.F ⊆ T.V
  positive : ∀ x ∈ T.V, 0 < T.c x
  room : 65536 * T.volume ≤ 2^r

structure Estimates (d U D : ℕ) : Prop where
  pos : 0 < d
  sub : d ≤ T.volume
  lower : T.volume ≤ U
  upper : U ≤ 1024*T.volume
  child : d ≤ D
  close : D ≤ 1024*d

lemma forward_le (hv : T.Valid) : T.forward ≤ T.volume :=
  Finset.sum_le_sum_of_subset_of_nonneg hv.subset (fun _ _ _ => Nat.zero_le _)

def key (s : Seed r) (j : Fin (r+1)) (x : Bits r) : Fin (2^r) :=
  ⟨gridBucket T.c T.rank (2^j.val) x (Hash.hash s x),
    (Nat.div_le_self _ _).trans_lt (T.rank (Hash.hash s x)).isLt⟩

def inBucket (s : Seed r) (j : Fin (r+1)) (k : ℕ) (x : Bits r) :=
  x ∈ T.V ∧ (T.key s j x).val = k

/-- The first label is the least occupied *bucket* in F. A unique
parent member there is enough: no tie-breaking on scores is needed. -/
structure Replies where
  first : Option ℕ
  read : ℕ → Option ℕ
  exceptAt : ℕ → ℕ → Option ℕ

structure Matches (s : Seed r) (j : Fin (r+1)) (R : Replies) : Prop where
  first : LabelResult (T.key s j) (· ∈ T.F) R.first
  read : ∀ k < 2^r, LabelResult T.rank (T.inBucket s j k) (R.read k)
  exceptAt : ∀ k < 2^r, ∀ b < 2^r, LabelResult T.rank
    (fun x => T.inBucket s j k x ∧ (T.rank x).val ≠ b) (R.exceptAt k b)

structure Code (r L : ℕ) where
  pos : Fin L
  exponent : Fin (r+1)
  index : ℕ

def tryCode (j : Fin (r+1)) (U D : ℕ) (R : Replies) (i : Fin L) : Option (Code r L) :=
  R.first.bind fun k =>
    if k*D^2 ≤ 16*1024^2*U^2 then
      (R.read k).bind fun b => if R.exceptAt k b = none then some ⟨i,j,k⟩ else none
    else none

def encode (j : Fin (r+1)) (U D : ℕ) (R : Fin L → Replies) :=
  (List.finRange L).findSome? (fun i => tryCode j U D (R i) i)

def decode (read : Fin L → Fin (r+1) → ℕ → Option ℕ) (c : Code r L) :=
  read c.pos c.exponent c.index

def Isolated (s : Seed r) (j : Fin (r+1)) (k : ℕ) (x : Bits r) : Prop :=
  x ∈ T.F ∧ T.inBucket s j k x ∧ ∀ y, T.inBucket s j k y → y = x

def Certified (σ : Fin L → Seed r) (j : Fin (r+1)) (d U D : ℕ)
    (c : Code r L) : Prop :=
  c.exponent = j ∧ c.index < 2^r ∧ c.index*D^2 ≤ 16*1024^2*U^2 ∧
    2^c.index.size * d^2 ≤ 2^45 * T.volume^2 ∧
    ∃ x, T.Isolated (σ c.pos) c.exponent c.index x

theorem decode_eq (σ : Fin L → Seed r) (j : Fin (r+1)) (d U D : ℕ)
    (c : Code r L) (hc : T.Certified σ j d U D c) :
    ∃ x ∈ T.F, ∀ read, LabelResult T.rank
        (T.inBucket (σ c.pos) c.exponent c.index) (read c.pos c.exponent c.index) →
      decode read c = some (T.rank x).val := by
  obtain ⟨x,hx,hb,hu⟩ := hc.2.2.2.2
  refine ⟨x,hx,?_⟩
  intro read h
  unfold decode
  cases he : read c.pos c.exponent c.index with
  | none => exact ((h.1.mp he) ⟨x,hb⟩).elim
  | some k =>
    obtain ⟨y,hy,rfl,_⟩ := h.2 k he
    rw [hu y hy]

end Direction
end PathPrinting.Forest
