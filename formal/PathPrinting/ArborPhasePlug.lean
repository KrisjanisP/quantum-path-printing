module

public import PathPrinting.ArborLastGate
public import PathPrinting.ArborAlternate

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Forest

variable {N n u p q d r l : ℕ} {A : Type}

def before (n u p : ℕ) (mark : Fin (2^u) → Bool) (on : Bool) :
    {d : ℕ} → Panel n u p d → Field d r l → Field d r l
  | _, .idle => id
  | _, .live q _ => light u n p q mark on

def plus (h : n ≤ 2^u) (p : ℕ) (on : Bool) :
    {d : ℕ} → Panel n u p d → Bay d r l → Bool
  | _, .idle => fun _ => true
  | _, .live q b => fun z => !on || (pins (PinPhase.labels h p q b)).bit z.1.1

variable (h : n ≤ 2^u) (J : Panel n u p d)
  (m : Fin (2^u) → Bool) (keep : Fin n → Fin n → Bool)

theorem before_eq (on : Bool) (x : Field d r l) :
    before n u p m on J x =
      (J.face h keep (fun a => m (Fin.castLE h a))).firstHalf on x := by
  cases J with
  | idle => rfl
  | live q b => exact light_eq p q h m on x

theorem plus_eq (mark : Fin n → Bool) (on : Bool) (x : Bay d r l) :
    plus h p on J x = (J.face h keep mark).lastSign on x := by
  cases J with
  | idle => rfl
  | live q b => exact congrArg (fun y => !on || y) (pins_bit h p q b x.1.1)

/-- Charge two captures per control, to compute and to clear its output.
The short-branch control is needed for each Hadamard sweep. The branch
toggle and two signs are separate. Hadamards retain their basic tariff. -/
def price (h : n ≤ 2^Nat.clog 2 N) (f : TagFields N) (p r l : ℕ) :
    {d : ℕ} → Panel n (Nat.clog 2 N) p d → ℕ
  | _, .idle => 0
  | _, .live q b => 2*((targets N f p).cost + (pins (PinPhase.labels h p q b)).cost +
      (below (Nat.clog 2 N) n).cost + 2*(below (p+q) (2^p)).cost +
      (empty (p+q)).cost + (empty (Nat.clog 2 N+1+(p+q)+(r+l*r))).cost) + 3

def rotations : {d : ℕ} → Panel n u p d → ℕ
  | _, .idle => 0
  | _, .live q _ => 2*(p+(p+q))

theorem rotations_eq (mark : Fin n → Bool) :
    rotations J = (J.face h keep mark).rotations := by
  cases J with
  | idle => rfl
  | live q b => simp only [rotations,Panel.face,Head.rotations,Comparison.wires_length]

variable (e : n ≤ 2^Nat.clog 2 N) (f : TagFields N) (K : Panel n (Nat.clog 2 N) p d)
  (S : Reader A d r l) (O : A → Word r)

theorem opening_eq (on : Bool) (x : Field d r l) :
    opening n p f on K x = before n _ p (targets N f p).bit on K x := by
  cases K with
  | idle => rfl
  | live q b => exact opening_live n p q f on b x

theorem closing_eq (on : Bool) (x : Bay d r l → ℝ) :
    closing e p on K x = fun z => if plus e p on K z then x z else -x z := by
  cases K with
  | idle => rfl
  | live q b => exact closing_live e p on q b x

/-- The two sign decisions and the full physical reflection surround
the same enabled/disabled permutation, with no logical layout input. -/
def pulse : Reader.Pulse d r l :=
  let t := Script.run S.move O
  (((t.1,t.2.1) : Reader.Counts) + (0,price e f p r l K),fun on x =>
    let a := opening n p f on K x
    let y := Ripple.permute (t.2.2 on) (Ripple.inject (Reader.dock S.home d r l) a.ofLp)
    WithLp.toLp 2 (closing e p on K fun z => y (z,S.home)))

theorem pulse_eq {mark : Fin n → Bool}
    (hm : ∀ a, (targets N f p).bit (Fin.castLE e a) = mark a) :
    let t := S.turn (K.face e keep mark) O
    pulse e f K S O = (t.1 + (0,price e f p r l K),t.2) := by
  dsimp only [pulse,Reader.turn]
  refine Prod.ext rfl ?_
  funext on x
  simp only [opening_eq,closing_eq,before_eq e K _ keep,funext hm,plus_eq e K keep mark]

def allowance (u r l : ℕ) := 3200*u^2+8*(r*(l+1))

theorem price_le (r l : ℕ) (hu : 22 ≤ Nat.clog 2 N) (hd : d ≤ 27*Nat.clog 2 N) :
    price e f p r l K ≤ allowance (Nat.clog 2 N) r l := by
  cases K with
  | idle => exact Nat.zero_le _
  | live q b =>
    let u := Nat.clog 2 N
    have ht : (targets N f p).gates.length ≤ 400*u^2 + 140*u + 15 := by
      apply ((Beacon.plan N f).gates_length p).trans
      change 2*(2*(10*u*(10*u+1))+(2*(10*u+1)+1)) + 3*(2*(10*u+1)+1) ≤ _
      exact le_of_eq (by ring)
    have hb : (pins (PinPhase.labels e p q b)).gates.length ≤
        4*(2*((u+1+(p+q))+1)+1) := PinPhase.program_length _
    simp only [price,Test.cost_eq,below,empty,Ripple.program_length,allowance]
    rw [Nat.mul_add r l 1,Nat.mul_one,Nat.mul_comm r l]
    have hu₂ : 22*u ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_right u hu
    unfold u at *
    omega

end PathPrinting.Physical.Halo
