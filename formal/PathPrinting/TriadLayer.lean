module

public import PathPrinting.MaskDyadic
public import PathPrinting.TriadPad
public import PathPrinting.TriadBasis
public import PathPrinting.TriadAddr
public import PathPrinting.TriadParams

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Triad
open Thin

variable {k n d g h : ℕ}

theorem room (hr : rank k ≤ 160*h) (n d g : ℕ) :
    rank k+rank k ≤ digits n d g (32*h) := by
  unfold digits fieldBits
  omega

def pick (k n d g h : ℕ) (hr : rank k ≤ 160*h) : Mask n (digits n d g (32*h)) :=
  fun z => event k (slot n d h) (fun j => z (Fin.castLE (room hr n d g) j))

theorem layer (hn : n ≤ 2^h) (hd : 1 ≤ d) (hg : d+1 ≤ g) (hl : 4 ≤ g) (hu : g ≤ h)
    (hr : 124*h ≤ rank k) (hs : rank k ≤ 160*h) :
    Layer (pick k n d g h hs) (rate d g) (2/2^g) (2/(2:ℝ)^(32*h)) (allowance g (32*h)) := by
  have hidx (i) : slot n d h i < 2^(3*h) :=
    (address h (Forest.sortedEnds i.1).1.val (Forest.sortedEnds i.1).2.val i.2.val).isLt
  have hd' := le_trans (show d ≤ h by omega) (Nat.lt_two_pow_self (n := h)).le
  have hh := (moments k _ (slot_inj hn hd') hidx).dyadic hd hg (Nat.le_add_left 1 (32*h/g))
    ((fits le_rfl hl hu).trans hr)
  have hh' := hh.prefix (room hs n d g)
  have hδ : (2:ℝ)/2^(g*(32*h/g+1)) ≤ 2/2^(32*h) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.lt_mul_div_succ _ (by omega : 0 < g)).le)
  exact ⟨hh'.rate,hh'.rel,hh'.risk.trans hδ,hh'.stays,fun s => (hh'.tail s).trans hδ⟩

end PathPrinting.Blocks.Triad
