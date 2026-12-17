module

public import PathPrinting.ArborAddress
public import PathPrinting.ArborParallel

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.Selector.Pinout

variable {A : Type} {n u p r l d : ℕ} {B : Adapter (Fin n) A p r l} (P : Pinout u B)
    (s : Fin n) (H : Head (Fin n) p d)

theorem reader_counts (W : Word (u+p) → Word r) :
    let R := P.reader s H
    (R.turn H (raw W)).1 = inflate n u p (Reader.shiftCost H l) ∧
      (R.decode H (raw W)).1 = inflate n u p (Reader.readCost H l) := by
  let R := P.reader s H
  obtain ⟨hm,hml,hf,hfl⟩ := P.reader_size s H
  have hl := Script.run_length R.move (raw W)
  have hk := Script.run_length R.read (raw W)
  rw [hml,Script.run_calls,hm] at hl
  rw [hfl,Script.run_calls,hf] at hk
  exact ⟨Prod.ext ((Script.run_calls R.move _).trans hm) (Nat.add_left_cancel hl),
    Prod.ext ((Script.run_calls R.read _).trans hf) (Nat.add_left_cancel hk)⟩

variable [DecidableEq A] (O : A → Word r) (W : Word (u+p) → Word r)
    (hw : ∀ a, W (P.address a) = O a)

include hw in
theorem simulates :
    (Reader.build H B s).Simulates (P.reader s H) H O (raw W) (inflate n u p) := by
  have fits := Reader.build_fits H B s
  obtain ⟨hm,hf⟩ := fits.costs O
  have hc := P.reader_counts s H W
  refine ⟨hc.1.trans (congrArg _ hm.symm),?_,hc.2.trans (congrArg _ hf.symm),?_⟩
  · funext on x
    exact (P.reader_turn s H O W hw on x).trans (fits.turn O on x).symm
  · funext x
    rw [fits.decode O]
    have he := (P.reader_run s H O W hw true (ready d r l (x,zero d))).2
    simp only [Reader.decode,Script.run_eval,he,H.output B s]

end PathPrinting.Physical.Selector.Pinout
