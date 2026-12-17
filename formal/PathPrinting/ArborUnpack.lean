module

public import PathPrinting.ArborLatch
public import PathPrinting.ArborSocketBits

@[expose] public section
namespace PathPrinting.Physical.Chip

variable {n u p r l d : ℕ} {A T Z I : Type} {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  (C : Chip h B T Z) (req : Word d → Request (Fin n) p)
  (place : Word d → Option (Request (Fin n) p) → Word d)

def dock (d : ℕ) := (C.seed (zero _),zero d)

/-- The decoder and output register are computed and uncomputed even
in a disabled sector. Only the d separate latch gates use the control. -/
def copy (I : Type) : Track I Z d r l :=
  let t := C.probe req place I
  t ++ latchScript I Z d r l ++ t.inverse

theorem copy_size (I : Type) :
    (C.copy req place I).count = 0 ∧
      (C.copy req place I).length = 2*(C.code.length+1)+d := by
  have hs := C.probe_size req place I
  simp only [copy,Script.count_append,Script.count_inverse,Script.length_inverse,
    List.length_append,hs.1,hs.2,latchScript_count,latchScript_length]
  exact ⟨trivial,by omega⟩

def wrap (t : Script I (Word d) r l d) : Track I Z d r l :=
  let a := t.relay (Z × Word d)
  a ++ C.copy req place I ++ a.inverse

theorem wrap_size (t : Script I (Word d) r l d) :
    (C.wrap req place t).count = 2*t.count ∧
      (C.wrap req place t).length = 2*t.length + 2*(C.code.length+1)+d := by
  have hs := C.copy_size req place I
  simp only [wrap,Script.count_append,Script.count_inverse,Script.length_inverse,
    List.length_append,hs.1,hs.2,Script.relay_count,Script.relay_length]
  constructor <;> omega

variable {C} [Fintype Z] (f : C.Fits)

include f in
theorem Fits.copy_eval (O : Plug I Z d → Word r) (on : Bool)
    (x v : Word d) (ys : Replies r l) (a : I) :
    (C.copy req place I).eval O on (((x,v),ys),a,C.dock d) =
      (((x,xorWord v (if on then place x (B.decode (req x) ys) else zero d)),ys),a,C.dock d) := by
  rw [copy,Script.eval_append,Script.eval_inverse,Equiv.trans_apply]
  apply (Equiv.symm_apply_eq _).mpr
  rw [Script.eval_append,Equiv.trans_apply,dock,f.probe_eval,latchScript_eval,f.probe_eval]

include f in
theorem Fits.wrap_eval (t : Script I (Word d) r l d)
    (copy : Bool → Equiv.Perm (Bay d r l))
    (hc : ∀ b x v ys, copy b ((x,v),ys) =
      ((x,xorWord v (if b then place x (B.decode (req x) ys) else zero d)),ys))
    (O : I → Word r) (b : Bool) (x : Bay d r l) (a : I) :
    (C.wrap req place t).eval (fun y => O y.1) b (x,a,C.dock d) =
      let v := (t ++ Script.free copy ++ t.inverse).eval O b (x,a)
      (v.1,v.2,C.dock d) := by
  have he (v : Bay d r l) (j : I) :
      (C.copy req place I).eval (fun y => O y.1) b (v,j,C.dock d) =
        (copy b v,j,C.dock d) := by
    rcases v with ⟨⟨z,w⟩,ys⟩
    rw [hc,f.copy_eval]
  rw [wrap,Script.eval_append,Script.eval_inverse,Equiv.trans_apply]
  apply (Equiv.symm_apply_eq _).mpr
  simp only [Script.eval_append,Script.eval_inverse,Equiv.trans_apply,Script.relay_eval,he]
  let e := t.eval O b
  let v := e (x,a)
  let y := (copy b v.1,v.2)
  change (y.1,y.2,C.dock d) = ((e (e.symm y)).1,(e (e.symm y)).2,C.dock d)
  rw [Equiv.apply_symm_apply]

end PathPrinting.Physical.Chip
