module

public import PathPrinting.ArborFirstGate

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo

variable {n u d r l : ℕ} (h : n ≤ 2^u) (p : ℕ) (on : Bool)

def signAction (on b : Bool) (x : Bay d r l → ℝ) (z : Bay d r l) :=
  if !on || b then x z else -x z

def closingPulse (c : Test (Word d) (PinPhase.Gate d) (PinPhase.Bank d))
    (x : Bay d r l → PinPhase.Bank d → Bool → ℝ) :=
  let g := fun z : Bay d r l => z.1.1
  c.toggle g (Test.usingBit (signAction on) (c.toggle g x))

theorem closingPulse_load (c : Test (Word d) (PinPhase.Gate d) (PinPhase.Bank d))
    (x : Bay d r l → ℝ) :
    closingPulse on c (Test.lift c.seed false x) =
      Test.lift c.seed false (fun z => signAction on (c.bit z.1.1) x z) := by
  refine c.sandwich (fun z : Bay d r l => z.1.1) (U := signAction on) ?_ ?_ x
  · intro b i y w he
    rw [signAction,signAction,he i rfl]
  · intro b i
    simp [signAction]

def closing : {d : ℕ} → Panel n u p d → (Bay d r l → ℝ) → Bay d r l → ℝ
  | _, .idle, x => x
  | _, .live q b, x =>
    let c := pins (PinPhase.labels h p q b)
    fun z => closingPulse on c (Test.lift c.seed false x) z c.seed false

theorem closing_live (q : ℕ) (b : Fin 2 → Option (Fin n))
    (x : Bay (u+1+(p+q)) r l → ℝ) :
    closing h p on (.live q b) x =
      fun z => signAction on ((pins (PinPhase.labels h p q b)).bit z.1.1) x z := by
  funext z
  simp only [closing,closingPulse_load,Test.lift,and_self,ite_true]

end PathPrinting.Physical.Halo
