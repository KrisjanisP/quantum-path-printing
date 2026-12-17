module

public import PathPrinting.ArborPanel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor.Front
open Physical Slots
open scoped GraphFlow

theorem frozen {n a D : ℕ} {X : Type} {G : SimpleGraph (Fin n)}
    (P : Ports G (Nat.clog 2 D)) (hd : 0 < D) (hD : D ≤ population n)
    (hu : 0 < digits n) (hs : 20 ≤ digits n) (F : SimpleGraph (Fin n))
    (T : ℕ) (mask : FilterData (Fin n) (a+5) T) (x : Fin n) (H J prec : ℕ)
    (post : Option (Sym2 (Fin n)) → X) (null : X) (hh : H ≤ 2^(21*digits n)) :
    let L : Line n a X := ⟨T,mask,.two x x true,H,J,prec,post,null⟩
    (idle (Nat.clog 2 D) hu).Fitted (L.logical D F) G P .idle := by
  intro L
  let M := L.logical D F
  have hcs : ∑ v, seats n D v ≤ 2*(population n)^2 := by
    calc
      _ ≤ 2*D*population n := (slot_total (Fin n) (hd.trans_le hD) hd).2
      _ ≤ _ := by
        rw [sq,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
  have hcard : Fintype.card (Slots.Idx Bool F.edgeSet M.Spares) ≤
      Fintype.card (Word (27*digits n)) := by
    rw [Fintype.card_pi_const,Fintype.card_bool]
    exact slot_basis_bits F (fun _ : Bool => x) (seats n D) (by decide)
      hs (Nat.le_pow_clog (by decide) _) hcs hh
  obtain ⟨e,he⟩ := place_two hcard Function.Embedding.inl (idlePins hu)
  have hf : M.Frozen := M.layout.coincident_fixed H Slots.scale ∅ rfl
  have hb : (scanPair (idlePins hu) true).run = Ripple.inject (parked e) M.pinState.ofLp := by
    calc
      _ = Ripple.inject (parked (Function.Embedding.inl.trans e))
          (fun b => Slots.scale * signs (signOf true) b) := by
        rw [he]
        exact scanPair_run _ _
      _ = _ := (start_inject (A := Bool) (E := F.edgeSet) (D := M.Spares)
        e Slots.scale (signs (signOf true))).symm
  exact ⟨e,1,⟨Or.inr ⟨hf,rfl⟩,le_rfl,hb,fun _ => rfl,Or.inr ⟨hf,rfl⟩⟩,
    Or.inr ⟨hf,rfl,rfl⟩⟩

end PathPrinting.Forest.Arbor.Front
