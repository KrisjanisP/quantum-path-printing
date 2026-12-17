module

public import PathPrinting.DirectScript

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
variable {V A : Type} {d r l p b : ℕ}

/-- Fixed programs, shared across every oracle and control sector.
`home` is a valid address, not a distinguished query outside the domain. -/
structure Reader (A : Type) (d r l : ℕ) where
  home : A
  move : Script A (Word d) r l d
  read : Script A (Word d) r l d

namespace Reader
variable (R : Reader A d r l) (H : Head V p d) (B : Adapter V A p r l) (s : V)

structure Fits : Prop where
  move_eq : ∀ O on x, Script.eval R.move O on (x,R.home) = (H.shift B s O on x,R.home)
  read_eq : ∀ O on x, Script.eval R.read O on (x,R.home) = (H.fetch B s O on x,R.home)
  moves : Script.count R.move = H.active*(4*(l+1))
  reads : Script.count R.read = H.active*(2*(l+1))
  move_size : R.move.length = H.active*(4*(l+1)) + H.active*(8*(l+1)+3)
  read_size : R.read.length = H.active*(2*(l+1)) + H.active*(4*(l+1)+1)

def build : Reader A d r l :=
  let home := B.first (s,0)
  ⟨home,H.shiftScript B s home,H.fetchScript B s home⟩

theorem build_fits : (build H B s).Fits H B s := by
  let home := B.first (s,0)
  obtain ⟨hf,hf',he⟩ := H.shiftScript_spec B s home
  obtain ⟨hg,hg',hd⟩ := H.fetchScript_spec B s home
  exact ⟨he,hd,hf,hg,hf',hg'⟩

theorem exists_fitted : ∃ R : Reader A d r l, R.Fits H B s :=
  ⟨build H B s,build_fits H B s⟩

def dock (home : A) (d r l : ℕ) : Bay d r l ↪ Attached A (Word d) r l d :=
  ⟨fun x => (x,home),fun _ _ h => congrArg Prod.fst h⟩

variable (O : A → Word r)

abbrev Counts := ℕ × ℕ

def shiftCost (l : ℕ) : Counts := (H.active*(4*(l+1)),H.active*(8*(l+1)+3))

def readCost (l : ℕ) : Counts := (H.active*(2*(l+1)),H.active*(4*(l+1)+1))

/-- The two controls index a single schedule, including the disabled
slices. Extract the home slice only after the address has been restored. -/
def turn : Counts × (Bool → Field d r l → Field d r l) :=
  let t := Script.run R.move O
  ((t.1,t.2.1),fun on x =>
    let y := Ripple.permute (t.2.2 on)
      (Ripple.inject (dock R.home d r l) (H.firstHalf on x).ofLp)
    WithLp.toLp 2 (fun z => if H.lastSign on z then y (z,R.home) else -y (z,R.home)))

def decode : Counts × (Word d → Option (Sym2 V)) :=
  let t := Script.run R.read O
  ((t.1,t.2.1),fun x =>
    let y := t.2.2 true (ready d r l (x,zero d),R.home)
    H.finish x y.1.1.2)

variable {R H B s} (h : R.Fits H B s)
include h

theorem Fits.costs :
    (R.turn H O).1 = shiftCost H l ∧ (R.decode H O).1 = readCost H l := by
  have hm := Script.run_length R.move O
  have hr := Script.run_length R.read O
  rw [h.move_size,Script.run_calls,h.moves] at hm
  rw [h.read_size,Script.run_calls,h.reads] at hr
  exact ⟨Prod.ext ((Script.run_calls R.move O).trans h.moves) (Nat.add_left_cancel hm),
    Prod.ext ((Script.run_calls R.read O).trans h.reads) (Nat.add_left_cancel hr)⟩

theorem Fits.coherent (v : Bool × Bay d r l → ℂ) :
    Ripple.permute (sector (Script.run R.move O).2.2)
        (Ripple.inject (withHome R.home _) v) =
      Ripple.inject (withHome R.home _) (Ripple.permute (sector (H.shift B s O)) v) := by
  rw [Script.run_eval]
  apply Ripple.permute_inject
  rintro ⟨b,x⟩
  exact Prod.ext rfl (h.move_eq O b x)

theorem Fits.transfer (on : Bool) (x : Field d r l) :
    Ripple.permute ((Script.run R.move O).2.2 on)
        (Ripple.inject (dock R.home d r l) x.ofLp) = Ripple.inject (dock R.home d r l)
      (Ripple.permute (H.shift B s O on) x.ofLp) := by
  rw [Script.run_eval]
  exact Ripple.permute_inject _ _ _ (h.move_eq O on) _

theorem Fits.turn (on : Bool) (x : Field d r l) :
    (R.turn H O).2 on x = if on then H.step B O s x else x := by
  rw [← H.controlled B s O on x]
  apply WithLp.ofLp_injective
  funext z
  dsimp only [Reader.turn]
  rw [h.transfer]
  have he (v : Bay d r l → ℝ) :
      Ripple.inject (dock R.home d r l) v (z,R.home) = v z :=
    Ripple.inject_apply (dock R.home d r l) v z
  simp only [he]
  rfl

theorem Fits.decode (x : Word d) : (R.decode H O).2 x = H.emit B O s x := by
  simp only [Reader.decode,Script.run_eval,h.read_eq,H.output B s]

end Reader
end PathPrinting.Physical
