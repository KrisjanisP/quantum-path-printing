module

public import PathPrinting.ArborGuarded

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Ingress

variable {n u p r l d : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n)
  {keep : Fin n → Fin n → Bool} (mark : Fin n → Bool)
  [Fintype Z] [DecidableEq A] (hc : C.Fits) (hf : F.Agrees h keep)
  (J : Panel n u p d) (O : A → Word r) (W : Word (u+p) → Word r)
  (hw : ∀ a, W (P.address a) = O a)

include hc hf hw in
theorem Leads.docked (on : Bool) (x : Bay d r l) :
    let S := L.reader F s J
    let H := J.face h keep mark
    let w := fun y : Socket Z R u p (cells J) => Selector.raw W y.1
    (S.move.run w).2.2 on (x,S.home) = (H.shift B s O on x,S.home) ∧
      (S.read.run w).2.2 on (x,S.home) = (H.fetch B s O on x,S.home) := by
  have hh : (L.reader F s J).home =
      ((P.reader s (J.face h keep mark)).home,empty C F (cells J)) := by
    cases J <;> rfl
  have he := L.reader_eval F s mark hc hf (Selector.raw W) J on x
    (P.reader s (J.face h keep mark)).home
  have hr := P.reader_run s (J.face h keep mark) O W hw on x
  dsimp only at he hr ⊢
  rw [Script.run_eval,Script.run_eval,hh,he.1,he.2,hr.1,hr.2]
  exact ⟨rfl,rfl⟩

include hc hf hw in
theorem Leads.docked_wave (on : Bool) (x : Bay d r l → ℝ) :
    let S := L.reader F s J
    let H := J.face h keep mark
    let w := fun y : Socket Z R u p (cells J) => Selector.raw W y.1
    Ripple.permute ((S.move.run w).2.2 on) (Ripple.inject (Reader.dock S.home d r l) x) =
      Ripple.inject (Reader.dock S.home d r l) (Ripple.permute (H.shift B s O on) x) := by
  exact Ripple.permute_inject _ _ _
    (fun y => (L.docked F s mark hc hf J O W hw on y).1) x

end PathPrinting.Physical.Ingress
