module

public import PathPrinting.WireTape

@[expose] public section
noncomputable section
namespace PathPrinting
open Comparison Slots
variable {b k W : ℕ} {I : Type} [Fintype I]

namespace Ripple

/-- Incoming enable set, continuation bits and temporary control clear.
The comparison word and failure flags are part of the logical input. -/
def embed (b k : ℕ) (I : Type) : Ancillas b k × I ↪ Address b k I :=
  ⟨fun y => (true,fun _ => false,y.1.1,blank y.1.2 false,y.2),
    fun _ _ h => congrArg (fun y => ((y.2.2.1,y.2.2.2.1.1),y.2.2.2.2)) h⟩

def expand (v : Ancillas b k × I → ℝ) : Bank b k (EuclideanSpace ℝ I) :=
  pack (fun e => if e then (amplitudes b k I).symm v else 0)

def flatten (x : Bank b k (EuclideanSpace ℝ I)) : Address b k I → ℝ :=
  fun (e,a,f,y,i) => x e a f y i

theorem flatten_expand (v : Ancillas b k × I → ℝ) :
    flatten (expand v) = inject (embed b k I) v := by
  funext y
  by_cases hy : ∃ r, embed b k I r = y
  · obtain ⟨⟨⟨f,j⟩,i⟩,rfl⟩ := hy
    rw [inject_apply]
    simp [flatten,expand,pack,embed,blank,liftFrame,load_apply,amplitudes]
    rfl
  · rw [inject,Function.extend_apply' _ _ _ hy]
    rcases y with ⟨e,a,f,⟨j,s,t⟩,i⟩
    have hn : e = true → a = (fun _ => false) → s = (fun _ => false) → t = false → False := by
      rintro rfl rfl rfl rfl
      exact hy ⟨((f,j),i),rfl⟩
    cases e <;> cases t <;> by_cases ha : a = (fun _ => false) <;>
      by_cases hs : s = (fun _ => false) <;>
        simp_all [flatten,expand,pack,liftFrame,load_apply]

end Ripple

namespace Bits
variable {d : Driver b k} {s : ClockIn b}
  (h : width b ≤ W) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (m : Duo 7 W)

/-- Amplitude output of the individual gates, with no restriction
or renormalization of the resulting vector. -/
def Driver.fire (d : Driver b k) (v : Ancillas b k × I → ℝ) :=
  Ripple.flatten ((d.wired h U m).2.2 (Ripple.expand v))

theorem Driver.Valid.fire_eq (hd : d.Valid s) (v : Ancillas b k × I → ℝ) :
    d.fire h U m v = Ripple.inject (Ripple.embed b k I)
      (registerMap b k (1-1/(s.val:ℝ)) U v) := by
  rw [Driver.fire,Ripple.expand,hd.wired_eq,Driver.tape_eq,hd.evolve_eq,
    ← Ripple.flatten_expand,Ripple.expand]
  congr 2
  funext e
  cases e <;> simp [Ripple.enabled,registerMap,LinearEquiv.conj_apply_apply]

end Bits
end PathPrinting
