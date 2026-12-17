module

public import PathPrinting.TableFrames

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} [LinearOrder V] {A R m : ℕ}

/-- Inverse on the live image; unreachable words denote a halted
machine. This decoder establishes storage sufficiency, not gate cost. -/
def unpack (w : Register V A R m) : State V := by
  classical
  exact if h : ∃ s, Live A R m s ∧ pack A R m s = w
    then Classical.choose h else .leave [] []

theorem unpack_pack {s : State V} (hs : Live A R m s) :
    unpack (pack A R m s) = s := by
  have h : ∃ t, Live A R m t ∧ pack A R m t = pack A R m s := ⟨s,hs,rfl⟩
  rw [unpack,dite_eq_left h]
  exact pack_inj (Classical.choose_spec h).1 hs (Classical.choose_spec h).2

theorem unpack_live (w : Register V A R m) : Live A R m (unpack w) := by
  unfold unpack
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  · exact ⟨_,Small.empty,.nil⟩

def advance (ask : Node V) (w : Register V A R m) : Paid (Register V A R m) :=
  (step ask (unpack w)).send (pack A R m)

theorem advance_support {ask : Node V} (ha : Safe ask A R)
    {w z : Register V A R m} {i : ℕ} (h : (z,i) ∈ (advance ask w).support) :
    (unpack z,i) ∈ (step ask (unpack w)).support ∧ pack A R m (unpack z) = z := by
  obtain ⟨⟨s,j⟩,hs,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  obtain ⟨rfl,rfl⟩ := (show pack A R m s = z ∧ j = i from Prod.mk.inj he)
  rw [unpack_pack ((unpack_live w).advance ha hs)]
  exact ⟨hs,rfl⟩

end PathPrinting.Balls.Table
