module

public import PathPrinting.ArborParcel
public import PathPrinting.ArborPollStep
public import PathPrinting.ArborStepMark

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Search

variable {n a : ℕ} {A : Type} (b : Setup (Fin n)) (c : Fin n → ℕ)
  (ha : a+20 ≤ digits n) (u : Site (Fin n) a) (hu : SizeOK (Fin n) u.T)
  (m : Mode (Fin n) a) (Q : Search (⊤ : SimpleGraph (Fin n))) (h : Q = full b c u m)
  (x y : Fin n) (finish : ∀ R : Search (⊤ : SimpleGraph (Fin n)), R.ScanResult → A)

def stepAim : Mode (Fin n) a → Sym2 (Fin n) → Bool
  | none => fun _ => false
  | some d => stepMark b u d

theorem stepAim_eq : stepAim b u m = aim b u m := by
  cases m with
  | none => rfl
  | some d => exact funext (stepMark_eq b u d)

include h in
theorem searchWindow (ha : a+20 ≤ digits n) (hu : SizeOK (Fin n) u.T) :
    Q.ScanWindow (1/(population n:ℝ)^(a+128)) (names (Fin n)) (tags (Fin n) a) (digits n) := by
  rw [h]
  exact siteWindow b c u _ ha hu

/-- Only the clock-dependent answer type refers to the site. Once
projected to a reply, the active token has the same width for every site. -/
def searchBox : ConsoleStep b c a A (Parcel n a) :=
  let N := population n
  let t := edgeCount N Q.K Q.b (N^(a+128))
  let k := freshCount N Q.K Q.b (N^(a+128))
  have hw := searchWindow b c u m Q h ha hu
  have hc := siteCaps Q hw ha
  let p := (searchStep b c u m t k Q h x y (digits n)).map (finish Q)
  p.wrap (Q.searchPocket t k (digits n) (by simpa only [Fintype.card_fin] using hw.vertices)
    hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.1 hc.1 hc.2.1)
    ((searchSpan_le hw.large).trans (parcel_room n a))

theorem searchBox_realizes :
    (searchBox b c ha u hu m Q h x y finish).Realizes
      ((countSearch b c u m x y).post (finish (full b c u m))) := by
  subst Q
  let R := full b c u m
  let N := population n
  let t := edgeCount N R.K R.b (N^(a+128))
  let k := freshCount N R.K R.b (N^(a+128))
  have hw := siteWindow b c u (aim b u m) ha hu
  have hb (z) : R.answerPrice t k z ≤ 2^(400*digits n) := by
    change R.answerPrice (edgeCount (Fintype.card (Fin n)) R.K R.b _)
      (freshCount (Fintype.card (Fin n)) R.K R.b _) z ≤ _
    rw [edge_count R (a+128),fresh_count R (a+128)]
    exact hw.answerPrice_le z
  exact ((searchStep_realizes b c u m t k x y (digits n) (trialCount_pos _ _) hb).map
    (finish R)).wrap _ _

variable (mass : ℕ) (hm : mass = ∑ v, c v)

def scanBox : ConsoleStep b c a A (Parcel n a) :=
  let R := deviceStep b c u mass hm (stepAim b u m)
  searchBox b c ha u hu m R ((deviceStep_eq b c u mass hm _).trans
    (congrArg (spec b c u) (stepAim_eq b u m))) x y finish

theorem scanBox_realizes :
    (scanBox b c ha u hu m x y finish mass hm).Realizes
      ((countSearch b c u m x y).post (finish (full b c u m))) :=
  searchBox_realizes b c ha u hu m _ _ x y finish

end PathPrinting.Forest.Arbor
