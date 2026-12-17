module

public import PathPrinting.ArborIdle
public import PathPrinting.ArborLive
public import PathPrinting.ArborMasks

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor.Line
open Physical
open scoped GraphFlow

variable {n a D : ℕ} {X : Type} (L : Line n a X) {G F : SimpleGraph (Fin n)}
  (P : Ports G (Nat.clog 2 D)) (hd : 0 < D) (hD : D ≤ population n)
  (hp : ∀ v, ports G v ≤ D) (ha : a+22 ≤ digits n) (h : L.Ready)

theorem positive (ha : a+22 ≤ digits n) : 0 < digits n := by omega

def decode (D : ℕ) (hn : 0 < n) (ha : a+22 ≤ digits n) (h : L.Ready) :=
  let R := L.front (Nat.clog 2 D) (positive ha)
  interpretBus (naming n) hn h.scale ha (Nat.clog 2 D) R.span (L.encode D hn ha h R.panel)

include hd hD hp in
theorem fitted (hn : 0 < n) (hg : F ≤ G)
    (hk : Adapter.Keeps G F (FilterData.accept (positive ha) L.mask)) :
    (L.front (Nat.clog 2 D) (positive ha)).Fitted (L.logical D F) G P
      ((L.decode D hn ha h).face (naming n)) := by
  have hu : 20 ≤ digits n := by omega
  have hq : Nat.log 2 L.height ≤ 21*digits n :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.dyadic.ge.trans h.height)
  have ht := (L.labels D F).1
  rw [decode,encode_eq]
  obtain ⟨T,mask,pins,H,J,prec,post,null⟩ := L
  cases pins with
  | one x g =>
    let M : Line n a X := ⟨T,mask,.one x g,H,J,prec,post,null⟩
    let hi := Function.injective_of_subsingleton (fun _ : Unit => x)
    let w := pinWords (Front.names n) (Nat.clog 2 D) (Nat.log 2 H) (fun _ : Unit => x) hi
    refine Front.live P hd hD hp hu (M.logical D F) hg rfl one_ne_zero h.dyadic hq hi
      _ _ hk ht (fun _ => some x) ?_ (.single (w ())) ?_
    · intro v
      change (∃ _ : Fin 2, some x = some v) ↔ ∃ _ : Unit, x = v
      simp
    · change (PinProgram.single (w ())).run =
        Ripple.inject (parked w) (fun _ => (1:ℝ) * 1)
      rw [one_mul,PinProgram.single_eq w]
  | two x y neg =>
    let M : Line n a X := ⟨T,mask,.two x y neg,H,J,prec,post,null⟩
    let Fit := fun R : Front n (Nat.clog 2 D) => R.Fitted (M.logical D F) G P
      (R.panel.face (naming n) (FilterData.accept (positive ha) mask)
        (TargetData.test (seats n D) (vertexLabels (Fin n)) M.pins.data))
    change Fit (Front.choose (Nat.clog 2 D) (Nat.log 2 H) (positive ha) (.two x y neg))
    by_cases hxy : x = y
    · subst y
      have he : neg = true := h.pins rfl
      subst neg
      have he : Front.choose (Nat.clog 2 D) (Nat.log 2 H) (positive ha) (.two x x true) =
          Front.idle (Nat.clog 2 D) (positive ha) := by
        rw [Front.choose,dite_eq_left rfl]
      rw [he]
      exact Front.frozen P hd hD (positive ha) hu F T mask x H J prec post null h.height
    · let hi := Front.pair_inj hxy
      let w := pinWords (Front.names n) (Nat.clog 2 D) (Nat.log 2 H) (Front.pairPins x y) hi
      have ha' : Slots.scale ≠ (0:ℝ) := by unfold Slots.scale; positivity
      have he : Front.choose (Nat.clog 2 D) (Nat.log 2 H) (positive ha) (.two x y neg) =
          Front.duo (Nat.clog 2 D) (Nat.log 2 H) x y neg hxy := by
        rw [Front.choose,dite_eq_right hxy]
      rw [he]
      exact Front.live P hd hD hp hu (M.logical D F) hg rfl ha' h.dyadic hq hi
        _ _ hk ht (Front.owners x y) (Front.owners_eq x y) (scanPair w neg) (scanPair_run w neg)

end PathPrinting.Forest.Arbor.Line
