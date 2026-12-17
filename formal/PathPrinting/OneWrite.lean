module

public import PathPrinting.PaidSwap
public import PathPrinting.Reindex

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Paid
theorem seq_congr {A B : Type} (p : Paid A) {f g : A → Paid B}
    (h : ∀ a i, (a,i) ∈ p.support → f a = g a) : p.seq f = p.seq g := by
  ext y
  simp only [seq,PMF.bind_apply]
  apply tsum_congr
  rintro ⟨a,i⟩
  by_cases ha : p (a,i) = 0
  · simp [ha]
  · simp only [h a i ha]
end Paid

/-- A tick halts with a Boolean result, or writes at most one vertex
and supplies the next state. There is no operation to read past writes. -/
abbrev Tick (V S : Type) := Bool ⊕ (Option V × S)
abbrev Scribe (V S : Type) := S → Paid (Tick V S)

namespace Scribe
variable {V S : Type}

def append (v : Option V) (w : Bool × List V) := (w.1,v.toList ++ w.2)

/-- The list is the observation of the stream, not part of S. -/
def run (step : Scribe V S) : ℕ → S → Paid (Bool × List V)
  | 0, _ => Paid.ret (false,[])
  | k+1, x => (step x).seq fun result =>
      match result with
      | .inl b => Paid.ret (b,[])
      | .inr (v,y) => (run step k y).send (append v)

theorem length (step : Scribe V S) (k : ℕ) (x : S) (w : (Bool × List V) × ℕ)
    (h : w ∈ (run step k x).support) : w.1.2.length ≤ k := by
  induction k generalizing w x with
  | zero =>
    have hw : w = ((false,[]),0) := by simpa [run,Paid.ret] using h
    rw [hw]; exact le_rfl
  | succ k ih =>
    rw [run,Paid.seq] at h
    obtain ⟨⟨b,i⟩,_,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    rcases b with b | ⟨v,y⟩
    · have he : a = ((b,[]),0) := by simpa [Paid.ret] using ha
      rw [he]; exact Nat.zero_le _
    · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      have hh := ih y z hz
      cases v <;> simp [append] <;> omega

end Scribe
end PathPrinting
