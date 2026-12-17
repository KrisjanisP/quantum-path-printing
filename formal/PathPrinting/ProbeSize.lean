module

public import PathPrinting.ProbeStage
public import PathPrinting.ScanWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

def scaleSize (b J : ℕ) := 1 + (b+1)*(probeSize J+1) + (b+2)*1

theorem probe_sizes {b J u : ℕ} (hu : 20 ≤ u) (hb : b ≤ 2*u) (hj : J ≤ 4*u) :
    probeSize J + 2*1 ≤ 2^(100*u) ∧ scaleSize b J ≤ 2^(100*u) := by
  let z := 2^u
  have hz : 1048576 ≤ z := by
    simpa [z] using Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  have hz' : 2 ≤ z := by omega
  have huz : u ≤ z := Nat.le_of_lt (Nat.lt_two_pow_self (n := u))
  have one : Room z 1 0 := ⟨hz', by simp⟩
  have two : Room z 2 1 := ⟨hz', by simpa⟩
  have probe : Room z (probeSize J + 1) 2 := ⟨hz', by
    unfold probeSize
    nlinarith⟩
  have bs : Room z (b+1) 2 := ⟨hz', by nlinarith⟩
  have bt : Room z (b+2) 2 := ⟨hz', by nlinarith⟩
  constructor
  · have h := probe.add (two.mul one)
    have h' : Room z (probeSize J + 2*1) 100 :=
      ⟨hz', by have := (h.relax (e := 100) (by decide)).bound; omega⟩
    exact h'.bits
  · have h := (one.add (bs.mul probe)).add (bt.mul one)
    exact (show Room z (scaleSize b J) _ from h).relax (e := 100) (by decide) |>.bits

end PathPrinting.Forest.Terminal
