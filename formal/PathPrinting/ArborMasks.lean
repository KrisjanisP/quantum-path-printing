module

public import PathPrinting.ArborBorn

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor.Line
open Physical

variable {n a d : ℕ} {X : Type} (L : Line n a X)

def encode (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : L.Ready)
    (R : Panel n (digits n) (Nat.clog 2 D) d) : InputWord n a :=
  SeedWalk.joinDigits _ _ ((Panel.codec (naming n) hn _ _).put R,
    (maskCodec h.scale ha).put (L.mask.numbered,L.pins.data.numbered))

theorem encode_eq (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : L.Ready)
    (R : Panel n (digits n) (Nat.clog 2 D) d) :
    interpretBus (naming n) hn h.scale ha (Nat.clog 2 D) d (L.encode D hn ha h R) =
      ⟨R,FilterData.accept (by change 0 < digits n; omega) L.mask,
        TargetData.test (seats n D) (vertexLabels (Fin n)) L.pins.data⟩ := by
  simp only [encode,interpretBus,Equiv.symm_apply_apply,maskKeep,maskMark,FieldCodec.get_put]
  apply congrArg₂ (BusView.mk R)
  · funext x y
    rw [CutFields.scan_eq]
    have he := FilterData.numbered_eq (by change 0 < digits n; omega) L.mask x y
    rw [naming_eq] at he
    exact he
  · funext x
    rw [TagFields.scan_eq]
    have hv := TargetData.numbered_eq L.pins.data (seats n D) x
    rw [naming_eq] at hv
    exact hv

theorem width_le (hn : 0 < n) (ha : a+22 ≤ digits n) :
    busWidth (population n) a ≤ (accessWidth (a+5)+3)*digits n := by
  let x : Fin n := ⟨0,hn⟩
  have hm := maskWidth_le (.nil : (⊥ : SimpleGraph (Fin n)).Walk x x) ha
  change maskWidth (population n) a ≤ accessWidth (a+5)*digits n at hm
  change 1 + 2*(1+digits n) + maskWidth (population n) a ≤ _
  rw [Nat.add_mul]
  omega

end PathPrinting.Forest.Arbor.Line
end
