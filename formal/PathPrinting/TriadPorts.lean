module

public import PathPrinting.TriadPrefix
public import PathPrinting.TriadSmall
public import PathPrinting.TriadMeter
public import PathPrinting.ContestArrow

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin Kruskal Electrical

variable {k n d h g a m l w r : ℕ}

def accepts (p : Net k h d) (hn : n ≤ 2^h) (x y : Fin n) :=
  (permute p (names hn x y,ready false)).2.2.2

/-- Reject the neighbour in its old slot. A null is still a null. -/
def sieve {I : Type} (p : Net k h d) (hn : n ≤ 2^h) (read : Fetch (Fin n) I) :
    Fetch (Fin n) I :=
  fun x i => (read x i).bind fun y => if accepts p hn x y then some y else none

def Tests (hn : n ≤ 2^h) (p : Net k h d) (key : Sym2 (Fin n) → ℕ) (q : ℕ) : Prop :=
  ∀ x y t, permute p (names hn x y,ready t) =
    (names hn x y,ready (t ^^ decide (key s(x,y) < q)))

theorem Tests.filter {I : Type} {hn : n ≤ 2^h} {p : Net k h d}
    {key : Sym2 (Fin n) → ℕ} {q : ℕ} {G : SimpleGraph (Fin n)} {read : Fetch (Fin n) I}
    (hp : Tests hn p key q) (hr : Represents G read) :
    Represents (below G key q) (sieve p hn read) := by
  have he : sieve p hn read = filteredFetch read (fun u => decide (key u < q)) := by
    funext x i
    unfold sieve filteredFetch
    cases read x i with
    | none => rfl
    | some y =>
      have h : accepts p hn x y = decide (key s(x,y) < q) := by
        rw [accepts,hp]
        simp [ready]
      simp [h]
  rw [he]
  exact hr.filter _ (fun x y => by simp)

def allowance (h w : ℕ) := 120000000000*(w+1)*h^5

/-- Tape and cutoff are classical. Count the whole workspace, including
the input names, the two prefix counters and the arbitrary output bit. -/
def Capable (k h d w m a l : ℕ) (b : Mask n r) : Prop :=
  n ≤ 2^h ∧ Finite (Names h × Board k h d) ∧ Nat.card (Names h × Board k h d) ≤ 2^(720*h) ∧
    ∃ make : (Fin l → Fin r → Bool) → ℕ → Net k h d, ∀ z q,
      (make z q).length ≤ allowance h w ∧
      ∀ hn : n ≤ 2^h, Tests hn (make z q) (deck b m a z).key q

theorem capable (hr : rank k ≤ 160*h) (hh : 1 ≤ h) (hd : d ≤ h)
    (hl : l < 2^m) (hs : l < 2^h) (ha : a ≤ h) (hw : n ≤ 2^a)
    (hc : l ≤ 3072*(w+1)*h) :
    Capable k h d w m a l (pick k n d g h hr) := by
  obtain ⟨hf,hb⟩ := board_bits hh hr hd
  refine ⟨hw.trans (Nat.pow_le_pow_right (by decide) ha),hf,hb,cutList k n d g h hr a,
    fun z q => ⟨(prefix_length hr hh hd z a q).trans (gates_le hh hc),?_⟩⟩
  exact fun hn => prefix_run hr hn hl hs ha hw z q

theorem Capable.fetch {b : Mask n r} (hb : Capable k h d w m a l b)
    (z : Fin l → Fin r → Bool) (q : ℕ) :
    ∃ p : Net k h d, p.length ≤ allowance h w ∧ Tests hb.1 p (deck b m a z).key q ∧
      ∀ {I : Type} {G : SimpleGraph (Fin n)} {read : Fetch (Fin n) I},
        Represents G read → Represents (below G (deck b m a z).key q) (sieve p hb.1 read) := by
  obtain ⟨make,hmake⟩ := hb.2.2.2
  have hp := (hmake z q).2 hb.1
  exact ⟨make z q,(hmake z q).1,hp,fun hr => hp.filter hr⟩

end PathPrinting.Blocks.Triad
