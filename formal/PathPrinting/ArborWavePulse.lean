module

public import PathPrinting.ArborCoreMap

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Halo
open Forest Ingress
open scoped Classical

variable {N n d p r l : ℕ} {A : Type}

def launch (n p : ℕ) (f : TagFields N) (on : Bool) :
    {d : ℕ} → (J : Panel n (Nat.clog 2 N) p d) → Act (Bay d r l) (Foyer N p (cells J) d r l)
  | _, .idle => id
  | _, .live q _ => illuminate n p q f on

def finale {v : ℕ} (e : n ≤ 2^v) (p : ℕ) (on : Bool) :
    {d : ℕ} → Panel n v p d → Act (Bay d r l) (Booth d)
  | _, .idle => id
  | _, .live q b => fun x i z =>
    closingPulse on (pins (PinPhase.labels e p q b)) (fun j s t => x j (s,t)) i z.1 z.2

variable (e : n ≤ 2^Nat.clog 2 N) (f : TagFields N) (J : Panel n (Nat.clog 2 N) p d) (on : Bool)

def dark (d : ℕ) : Booth d := (PinPhase.fresh d,false)

theorem launch_load (x : Field d r l) :
    launch n p f on J (load (still N p (cells J) d r l) x.ofLp) =
      load (still N p (cells J) d r l) (opening n p f on J x).ofLp := by
  cases J with
  | idle => rfl
  | live q b =>
    rw [opening_live]
    exact illuminate_load n p q f on x

theorem finale_load (x : Bay d r l → ℝ) :
    finale e p on J (load (dark d) x) = load (dark d) (closing e p on J x) := by
  cases J with
  | idle => rfl
  | live q b =>
    rw [closing_live]
    funext j ⟨z,t⟩
    simp only [finale,load,dark,Prod.mk.injEq]
    exact congrFun (congrFun (congrFun
      (closingPulse_load on (pins (PinPhase.labels e p q b)) x) j) z) t

include e in
theorem launch_zero :
    (launch (r := r) (l := l) n p f on J) 0 = 0 := by
  have h := launch_load f J on (0 : Field d r l)
  rw [opening_eq,before_eq e J _ (fun _ _ => false)] at h
  have hz : (J.face e (fun _ _ => false) (fun a => (targets N f p).bit (Fin.castLE e a))).firstHalf
      on (0 : Field d r l) = 0 := by
    cases J with
    | idle => rfl
    | live q b => cases on <;> simp [Panel.face,Head.firstHalf]
  rw [hz] at h
  have z : load (still N p (cells J) d r l) (0 : Field d r l).ofLp = 0 := by
    funext i t
    simp [load]
  rwa [z] at h

theorem finale_zero : (finale (r := r) (l := l) e p on J) 0 = 0 := by
  have h := finale_load e J on (0 : Bay d r l → ℝ)
  have hz : closing e p on J (0 : Bay d r l → ℝ) = 0 := by
    rw [closing_eq]
    funext i
    simp
  have z : load (dark d) (0 : Bay d r l → ℝ) = 0 := by
    funext i t
    simp [load]
  rwa [hz,z] at h

variable (S : Reader A d r l) (O : A → Word r)

/-- No restriction to a clean slice occurs between the three operations. -/
def extended :=
  three (launch n p f on J) (transit ((S.move.run O).2.2 on)) (finale e p on J)

def fresh [DecidableEq A] (x : Field d r l) :=
  docked (still N p (cells J) d r l) S.home (dark d) x.ofLp

end PathPrinting.Physical.Halo
