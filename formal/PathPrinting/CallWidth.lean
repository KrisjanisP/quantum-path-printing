module

public import PathPrinting.SharedPool
public import PathPrinting.PulsePlans

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

variable {V A X Y : Type} [Fintype V] {u d e m : ℕ}

theorem Room.of_bits {N : ℕ} (hu : 1 ≤ u) (h : N ≤ 2^(d*u)) : Room (2^u) N d := by
  rw [Nat.mul_comm,pow_mul] at h
  exact ⟨by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hu,h⟩

theorem Room.full (hu : 1 ≤ u) (d : ℕ) : Room (2^u) (2^(d*u)) d :=
  Room.of_bits hu le_rfl

/-- Width in units of `u` bits, at the row-request level. The same
recipe and pool work for all starting budgets in the window. -/
def Narrow (V : Type) [Fintype V] (p : Paid A) (u d : ℕ) (P : Pricing := WalkDraw V) :=
  Shared P p (2^(400*u)) (2^(d*u))

theorem FixedCall.narrow {p : Paid A} {P : Pricing} (h : FixedCall V p u P) : Narrow V p u 1310 P := by
  obtain ⟨t,hl,hw⟩ := h
  rw [Narrow,show 1310*u = 400*u + 910*u by omega,pow_add]
  exact Shared.budgets hl (fun m hm => (hw m hm).2.2)

namespace Narrow
variable {p : Paid X} {P : Pricing}

theorem mono (h : Narrow V p u d P) (he : d ≤ e) : Narrow V p u e P :=
  Shared.mono h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ he))

theorem ret (x : X) : Narrow V (Paid.ret x) u d P :=
  (Shared.ret _ x _).mono (Nat.one_le_pow _ _ (by decide))

theorem send (h : Narrow V p u d P) (g : X → Y) : Narrow V (p.send g) u d P :=
  Shared.send h g

theorem seq (h : Narrow V p u d P) (hu : 1 ≤ u) {f : X → Paid Y}
    (hf : ∀ x, Narrow V (f x) u e P) :
    Narrow V (p.seq f) u (d + (max 400 e + 1)) P := by
  exact (Shared.seq h hf).mono
    ((Room.full hu d).mul ((Room.full hu 400).add (Room.full hu e))).bits

theorem machine (h : Narrow V p u d) (hu : 1 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hm : m < 2^(400*u)) : LocalMachine V p m ((d+802)*u) := by
  obtain ⟨t,W,hl,hc,hw⟩ := h
  rw [Nat.add_mul]
  exact local_machine (Recipe.localPlan_of (d := d*u) hl ⟨W,hc,hw m hm⟩) hu hv hm

end Narrow
end PathPrinting.Forest
