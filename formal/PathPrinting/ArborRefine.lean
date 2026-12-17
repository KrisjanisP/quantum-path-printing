module

public import PathPrinting.ArborRefit
public import PathPrinting.ArborEmbed
public import PathPrinting.ArborCircuit

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Chip

variable {n u p r l d : ℕ} {A T Z : Type} {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {C : Chip h B T Z} (P : Selector.Pinout u B) (s : Fin n)
  (keep : Fin n → Fin n → Bool) (mark : Fin n → Bool)
  (O : Selector.Label u p → Word r)

private theorem cross_expands (hd : d ≤ 27*u) :
    Script.Expands (factor u p l)
      (Script.free (A := Selector.Label u p) (cross d r l))
      (exchangeScript (Aux Z u p d) d r l) := by
  simp only [Script.Expands,exchangeScript_count,exchangeScript_length,Script.free,Script.count,
    List.length_cons,List.length_nil,mul_zero,Nat.add_zero,zero_add,mul_one,factor]
  exact ⟨trivial,by omega⟩

private theorem criteria {I J : Type} {m : ℕ} (R : Reader I d r l)
    (S : Reader (I × J) d r l) (H : Head (Fin n) p d) (W : I → Word r)
    (z : J) (home : S.home = (R.home,z))
    (hm : Script.Expands m R.move S.move) (hr : Script.Expands m R.read S.read)
    (reads : ∀ b x a, S.read.eval (fun y => W y.1) b (x,a,z) =
      let v := R.read.eval W b (x,a); (v.1,v.2,z))
    (moves : ∀ b x a, S.move.eval (fun y => W y.1) b (x,a,z) =
      let v := R.move.eval W b (x,a); (v.1,v.2,z)) :
    R.Refines S H W (fun y => W y.1) m :=
  Reader.of_extension R S H W z home moves reads
    (hm.within W (fun y => W y.1)) (hr.within W (fun y => W y.1))

/-- The auxiliary bank can be shared across all calls in a reading.
Agreement holds on every address with clean decoder and delivery banks. -/
theorem Fits.refines [Fintype Z] (f : C.Fits) (R : Panel n u p d) (hd : d ≤ 27*u) :
    (P.reader s (R.face h keep mark)).Refines (C.reader P s keep R) (R.face h keep mark)
      O (fun y => O y.1) (factor u p l) := by
  cases R with
  | idle =>
    exact Reader.of_extension _ _ _ _ (C.dock _) rfl (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) Reader.Within.zero Reader.Within.zero
  | live q pins =>
    have hs := f.pull_expands P s keep q hd
    have hm := (hs.append (cross_expands (Z := Z) hd)).append hs
    have he := f.pull_eval P s keep q O
    refine criteria _ _ _ O (C.dock _) rfl hm hs he ?_
    intro b x a
    simp only [reader,Selector.Pinout.reader,Panel.face,Script.eval_append,
      Equiv.trans_apply,he,exchangeScript_eval]
    rfl

end PathPrinting.Physical.Chip
