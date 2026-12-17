module

public import PathPrinting.OrientRow
public import PathPrinting.ContestSlip

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {R : Rules} {ζ Z : ℝ} {a b : Contender D}

def winner {D : SimpleGraph V} (a b : Contender D) (s t : Option Slip) : Contender D :=
  match shorter s t with
  | none => a
  | some r => if r.left then a else if r.right then b else a

theorem winner_ok (hz : ζ < 1) (hZ : IsResistance D x y Z)
    (hg : Significant D x y ζ Z) (ha : Eligible D x y R ζ a)
    (hb : Eligible D x y R ζ b) {s t : Option Slip}
    (hs : Checked D x y a.1 b.1 a.1 s) (ht : Checked D x y a.1 b.1 b.1 t) :
    Eligible D x y R ζ (winner a b s t) ∧
      (OnOptimum D x y a.1 ∨ OnOptimum D x y b.1 →
        OnOptimum D x y (winner a b s t).1) := by
  have hw : winner a b s t = a ∨ winner a b s t = b := by
    unfold winner
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl
  constructor
  · rcases hw with h | h <;> simp only [h, ha, hb]
  · intro ho
    by_cases hA : OnOptimum D x y a.1
    · by_cases hB : OnOptimum D x y b.1
      · rcases hw with h | h <;> simpa only [h] using (by assumption)
      · obtain ⟨r, hr, ⟨q, hq, hl, hr'⟩, hlen⟩ :=
          shorter_optimal hs ht (Or.inr hB)
        have hq' : q.length = D.dist x y := hq.trans hlen
        have hm := compulsory hZ.2.1.distinct hz hZ hg ha.1 hb.1 hA hB hq'
        have hleft : r.left = true := hl.mpr hm
        simpa [winner, hr, hleft] using hA
    · have hB := ho.resolve_left hA
      obtain ⟨r, hr, ⟨q, hq, hl, hr'⟩, hlen⟩ :=
        shorter_optimal hs ht (Or.inl hA)
      have hq' : q.length = D.dist x y := hq.trans hlen
      have hm := compulsory hZ.2.1.distinct hz hZ hg hb.1 ha.1 hB hA hq'
      have hright : r.right = true := hr'.mpr hm
      have hleft : r.left = false := by
        cases h : r.left
        · rfl
        · exact (hA ⟨q, hq', hl.mp h⟩).elim
      simpa [winner, hr, hleft, hright] using hB

end PathPrinting.Electrical
