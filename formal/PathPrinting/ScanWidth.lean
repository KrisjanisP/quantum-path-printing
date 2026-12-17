module

public import PathPrinting.ScanPool
public import PathPrinting.ScanAlphabet
public import PathPrinting.MeterWindow

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

/-- Arithmetic for pool cardinalities, with base `2^clog₂ n`. -/
structure Room (z x d : ℕ) : Prop where
  base : 2 ≤ z
  bound : x ≤ z^d

namespace Room
variable {z x y d e : ℕ}

theorem relax (h : Room z x d) (he : d ≤ e) : Room z x e :=
  ⟨h.base,h.bound.trans (Nat.pow_le_pow_right (by have := h.base; omega) he)⟩

theorem add (h : Room z x d) (g : Room z y e) : Room z (x+y) (max d e + 1) := by
  refine ⟨h.base,?_⟩
  rw [pow_succ]
  calc
    _ ≤ z^(max d e) + z^(max d e) := Nat.add_le_add (h.relax (le_max_left _ _)).bound
      (g.relax (le_max_right _ _)).bound
    _ = z^(max d e) * 2 := (Nat.mul_two _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h.base

theorem mul (h : Room z x d) (g : Room z y e) : Room z (x*y) (d+e) :=
  ⟨h.base,by rw [pow_add]; exact Nat.mul_le_mul h.bound g.bound⟩

theorem pow (h : Room z x d) (k : ℕ) : Room z (x^k) (d*k) :=
  ⟨h.base,by rw [pow_mul]; exact Nat.pow_le_pow_left h.bound _⟩

theorem bits {u : ℕ} (h : Room (2^u) x d) : x ≤ 2^(d*u) := by
  rw [Nat.mul_comm, pow_mul]
  exact h.bound

end Room

namespace Search
open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

theorem scanSize_le {u n k : ℕ} (hu : 20 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hn : n ≤ sampleBound u) (hk : k ≤ 10000*u^2) (hb : Q.b ≤ 20*u)
    (hc : Q.K ≤ 30*u) (hd : rounds V ≤ 14*u) :
    Q.scanSize k (n + Fintype.card V ^ 2 + 1) ≤ 2^(100*u) := by
  let z := 2^u
  have hz : 1048576 ≤ z := by
    simpa [z] using Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  have hz' : 2 ≤ z := by omega
  have huz : u ≤ z := Nat.le_of_lt (Nat.lt_two_pow_self (n := u))
  have one : Room z 1 0 := ⟨hz',by simp⟩
  have two : Room z 2 1 := ⟨hz',by simpa⟩
  have vertices : Room z (Fintype.card V) 1 := ⟨hz',by simpa [z]⟩
  have pairs : Room z (Fintype.card (V × V)) 2 := by
    rw [Fintype.card_prod]
    exact vertices.mul vertices
  have opts : Room z (Fintype.card (Option (V × V))) 3 := by
    rw [Fintype.card_option]
    exact pairs.add one
  have clocks : Room z (Fintype.card (Option Q.Clock)) 3 := by
    rw [Fintype.card_option]
    change Room z (Fintype.card (Fin (Q.K+1)) + 1) 3
    rw [Fintype.card_fin]
    exact (show Room z (Q.K+1) 2 from ⟨hz',by nlinarith⟩).add one
  have scales : Room z (Fintype.card Q.Scale) 2 := by
    change Room z (Fintype.card (Fin (Q.b+2))) 2
    rw [Fintype.card_fin]
    exact ⟨hz',by nlinarith⟩
  have hns : Room z n 5 := by
    apply Room.mk hz'
    apply hn.trans
    rw [show 5 = 3+2 by decide,pow_add]
    exact Nat.mul_le_mul (by
      exact le_trans (show 10^13 ≤ (1048576:ℕ)^3 by decide) (Nat.pow_le_pow_left hz _))
      (Nat.pow_le_pow_left huz _)
  have hks : Room z k 3 := by
    refine ⟨hz',hk.trans ?_⟩
    rw [show 3 = 1+2 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left huz _)
  have bools : Room z (Fintype.card Bool) 1 := by rw [Fintype.card_bool]; exact two
  have hrs : Room z (rounds V) 2 := ⟨hz',by nlinarith⟩
  have hbs : Room z (Q.b+2) 2 := ⟨hz',by nlinarith⟩
  have hcs : Room z (Q.K+1) 2 := ⟨hz',by nlinarith⟩
  have alphabet := (hns.add (vertices.pow 2)).add one
  have branch := alphabet.add one
  have retry := one.add (hks.mul ((branch.pow 6).add opts))
  have split := ((two.mul hbs).add one).add (scales.mul retry)
  have rnd := (branch.pow 1).add (bools.mul (split.add (opts.mul (branch.pow 1))))
  have drive := one.add (hrs.mul ((pairs.mul rnd).add opts))
  have scan := ((two.mul hcs).add one).add (clocks.mul (drive.add (opts.mul one)))
  exact (scan.relax (e := 100) (by decide)).bits

theorem scan_width {u n k : ℕ} (hu : 20 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hn : n ≤ sampleBound u) (hk : k ≤ 10000*u^2) (hb : Q.b ≤ 20*u)
    (hc : Q.K ≤ 30*u) (hd : rounds V ≤ 14*u) (x y : V) :
    FitsSize (Q.alphabet n k) (Q.firstScan n k x y) (2^(100*u)) :=
  (Q.firstScan_size n k _ (Q.alphabet_card n k) x y).mono
    (Q.scanSize_le hu hv hn hk hb hc hd)

end Search
end PathPrinting.Forest
