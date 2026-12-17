module

public import PathPrinting.ArborCapture
public import PathPrinting.QueryTurn

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Selector

/-- Every ordinary call was bracketed by two address permutations. Replace
each with the full selector list. The copy and cross are still unit entries. -/
def inflate (n u p : ℕ) : Reader.Counts →+ Reader.Counts where
  toFun z := (z.1,z.2 + 2*z.1*((program u p n).length-1))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_add,Prod.fst_add]
      ring

theorem program_pos (n u p : ℕ) : 1 ≤ (program u p n).length := by
  simp only [program,List.length_append,List.length_map,Switch.program_length]
  omega

namespace Pinout
variable {A : Type} {n u p r l d q : ℕ} {B : Adapter (Fin n) A p r l} (P : Pinout u B)
    (s : Fin n)

def reader : Head (Fin n) p d → Reader (Label u p) d r l
  | .idle => ⟨blank (P.address (B.first (s,0))),[],[]⟩
  | .live e _ _ k =>
    let a := B.first (s,0)
    let t := P.fetch e s k a
    ⟨blank (P.address a),t ++ Script.free (cross d r l) ++ t,t⟩

variable (H : Head (Fin n) p d)

theorem reader_size :
    let R := P.reader s H
    let m := inflate n u p (Reader.shiftCost H l)
    let f := inflate n u p (Reader.readCost H l)
    R.move.count = m.1 ∧ R.move.length = m.1 + m.2 ∧
      R.read.count = f.1 ∧ R.read.length = f.1 + f.2 := by
  cases H with
  | idle => simp [reader,inflate,Reader.shiftCost,Reader.readCost,Head.active,Script.count]
  | live e T pin k =>
    let t := P.fetch e s k (B.first (s,0))
    have hc : t.count = 2*(l+1) := (P.fetch_size e s k _).1
    have hl : t.length = 2*(l+1) + 4*(l+1)*(program u p n).length + 1 :=
      ((P.feed e s).execute_size n (P.address (B.first (s,0)))
        (fun b => (B.batch e s k b).copy)).2
    have he : (program u p n).length = ((program u p n).length-1)+1 := by
      have := program_pos n u p
      omega
    rw [he] at hl
    simp only [reader,Script.count_append,List.length_append,Script.free,Script.count,
      List.length_cons,List.length_nil,Reader.shiftCost,Reader.readCost,Head.active,inflate,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [hc,hl]
    refine ⟨?_,?_,?_,?_⟩ <;> ring

variable [DecidableEq A] (O : A → Word r) (W : Word (u+p) → Word r)
    (hw : ∀ a, W (P.address a) = O a)

include hw in
theorem reader_run (b : Bool) (x : Bay d r l) :
    let R := P.reader s H
    R.move.eval (raw W) b (x,R.home) = (H.shift B s O b x,R.home) ∧
      R.read.eval (raw W) b (x,R.home) = (H.fetch B s O b x,R.home) := by
  cases H with
  | idle => exact ⟨rfl,rfl⟩
  | live e T pin k =>
    have he := P.fetch_run e s k (B.first (s,0)) O W hw b
    refine ⟨?_,he x⟩
    have mid (v : Bay d r l) (a : Label u p) :
        (Script.free (cross d r l)).eval (raw W) b (v,a) = (cross d r l b v,a) := rfl
    simp only [reader,Script.eval_append,Equiv.trans_apply,he,mid]
    rfl

include hw in
theorem reader_turn (on : Bool) (x : Field d r l) :
    ((P.reader s H).turn H (raw W)).2 on x = if on then H.step B O s x else x := by
  let R := P.reader s H
  have he := fun v => (P.reader_run s H O W hw on v).1
  have ht : Ripple.permute ((R.move.run (raw W)).2.2 on)
      (Ripple.inject (Reader.dock R.home d r l) (H.firstHalf on x).ofLp) =
        Ripple.inject (Reader.dock R.home d r l)
          (Ripple.permute (H.shift B s O on) (H.firstHalf on x).ofLp) := by
    rw [Script.run_eval]
    exact Ripple.permute_inject _ _ _ he _
  rw [← H.controlled B s O on x]
  apply WithLp.ofLp_injective
  funext z
  dsimp only [Reader.turn]
  rw [ht]
  have hj (v : Bay d r l → ℝ) :
      Ripple.inject (Reader.dock R.home d r l) v (z,R.home) = v z :=
    Ripple.inject_apply (Reader.dock R.home d r l) v z
  rw [hj]
  rfl

end Pinout
end PathPrinting.Physical.Selector
