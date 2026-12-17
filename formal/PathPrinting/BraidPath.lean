module

public import PathPrinting.BraidPlot

@[expose] public section
namespace PathPrinting.Hidden.Braid.Setup
open Rail
variable {n K r q m : ℕ} {hk : K < n} (c : Setup r q m)

/-- Every successful path has the connector entrance, and none of the
other left entrances. A relabelling sends that entrance to a hanging arm. -/
theorem answer (b : Chart hk r q) {ok} (h : PrintsMatrix hk ok) :
    ∃ a : Names hk c.hr q → List (Fin n), (∀ y, ok (c.oracle y) (a y)) ∧
      ∀ z, a z.1 ≠ a (c.pair hk z).1 := by
  have ha (y : Names hk c.hr q) :
      ∃ w, ok (c.oracle y) w ∧ ∀ i, y.val (rail i 0 0) ∈ w ↔ i = home c.hr := by
    obtain ⟨p,hp,hw⟩ := h _ ((chart b y).valid c.full)
    exact ⟨p.support,hw,((chart b y).forced c.full p hp).2⟩
  choose a hok hm using ha
  refine ⟨a,hok,fun z he => ?_⟩
  have ht := (hm z.1 (home c.hr)).mpr rfl
  rw [he,← c.entrance z.1 z.2] at ht
  exact target_ne c.hr z.2.1 false ((hm (c.turn z.1 z.2) _).mp ht)

end PathPrinting.Hidden.Braid.Setup
