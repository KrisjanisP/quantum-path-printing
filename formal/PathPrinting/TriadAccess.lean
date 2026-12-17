module

public import PathPrinting.TriadGrid
public import PathPrinting.TriadListed

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin

variable {k h d n g : ℕ}

def taps (v : Addr h × Addr h) (j : Fin d) : Addr (3*h) :=
  address h v.1.val v.2.val j.val

def applyScript (q : Script k (3*h) d) : Register k h d → Register k h d
  | (v,a) => (v,execute q (taps v) a)

def operation (q : Script k (3*h) d) : Equiv.Perm (Register k h d) where
  toFun := applyScript q
  invFun := applyScript q.reverse
  left_inv := by rintro ⟨v,a⟩; simp only [applyScript,reverse]
  right_inv := by
    rintro ⟨v,a⟩
    have h := reverse q.reverse (taps v) a
    simpa only [applyScript,List.reverse_reverse] using congrArg (Prod.mk v) h

def edgeName (hn : n ≤ 2^h) (u : Sym2 (Fin n)) : Addr h × Addr h :=
  (Fin.castLE hn (Forest.sortedEnds u).1,Fin.castLE hn (Forest.sortedEnds u).2)

/-- A clean permutation for a whole layer. The gate list and the bit
bound hold before the edge, including the target's initial value. -/
def Wired (k h d : ℕ) {n q : ℕ} (b : Mask n q) : Prop :=
  Fintype.card (Register k h d) ≤ 2^(340*h) ∧
  ∃ make : (Fin q → Bool) → Script k (3*h) d, ∀ z,
    (make z).length ≤ 2000000*h^4 ∧
    ∀ (hn : n ≤ 2^h) (u : Sym2 (Fin n)) (t : B),
      operation (make z) (edgeName hn u,0,0,0,0,0,t) =
        (edgeName hn u,0,0,0,0,0,t+digit (b z u))

def build (k n d g h : ℕ) (hr : rank k ≤ 160*h) (z : Fin (digits n d g (32*h)) → Bool) :=
  script k h d (fun j => z (Fin.castLE (room hr n d g) j))

theorem build_run (hr : rank k ≤ 160*h) (hn : n ≤ 2^h)
    (z : Fin (digits n d g (32*h)) → Bool) (u : Sym2 (Fin n)) (t : B) :
    operation (build k n d g h hr z) (edgeName hn u,0,0,0,0,0,t) =
      (edgeName hn u,0,0,0,0,0,t+digit (pick k n d g h hr z u)) := by
  exact congrArg (Prod.mk (edgeName hn u))
    (mask_run k (fun j => z (Fin.castLE (room hr n d g) j))
      (slot n d h) u (taps (edgeName hn u)) (fun _ => rfl) t)

theorem wired (n g : ℕ) (hh : 1 ≤ h) (hr : rank k ≤ 160*h) (hd : d ≤ h) :
    Wired k h d (pick k n d g h hr) := by
  obtain ⟨hp,hb⟩ := estimate hh hr hd
  rw [Wired,register_card]
  refine ⟨Nat.pow_le_pow_right (by decide) hb,build k n d g h hr,fun z => ⟨?_,?_⟩⟩
  · exact (script_price k h d _).trans hp
  · exact fun hn u t => build_run hr hn z u t

end PathPrinting.Blocks.Triad
