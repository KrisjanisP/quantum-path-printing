module

public import PathPrinting.SharedDry
public import PathPrinting.PortRace

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

abbrev Stub (n : ℕ) := Option (Fin (n+1) × Bool × Bool)

def Stub.save (n : ℕ) : Option Slip → Stub n
  | none => none
  | some s => some (⟨min s.len n, Nat.lt_succ_of_le (min_le_right _ _)⟩, s.left, s.right)

def Stub.read {n : ℕ} : Stub n → Option Slip
  | none => none
  | some (k,l,r) => some ⟨k.val,l,r⟩

theorem Stub.close {V : Type} [DecidableEq V] {n : ℕ} (y : V) (bank : Verifier.Bank V n) :
    Stub.read (Stub.save n (Verifier.close y bank)) = Verifier.close y bank := by
  rcases bank with _ | ⟨v,k,l,r⟩
  · rfl
  · simp only [Verifier.close, Verifier.unpack, Verifier.finish]
    split
    · simp [Stub.save, Stub.read, min_eq_left (Nat.le_of_lt_succ k.isLt)]
    · rfl

def FitsCall {V : Type} [Fintype V] {D : SimpleGraph V} (n : ℕ) (call : Backup D) :=
  ∀ e f j z, z ∈ (call e f j).support → Stub.read (Stub.save n z.1) = z.1

theorem Runner.fitsCall {V I S : Type} [DecidableEq V] [Fintype V] (r : Runner V I S)
    (D : SimpleGraph V) (a : Fetch V I) (x y : V) (n m : ℕ) :
    FitsCall n (r.attempt D a x y n m) := by
  intro e f j z hz
  dsimp only [Runner.attempt] at hz
  rw [← Verifier.boundedDry_eq, Verifier.boundedDry, Paid.send] at hz
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  change Stub.read (Stub.save n (w.1.bind (Verifier.close y))) = w.1.bind (Verifier.close y)
  cases w.1 with
  | none => rfl
  | some bank => exact Stub.close y bank

theorem Stub.card (n u : ℕ) (hn : n+1 ≤ 2^u) : Fintype.card (Stub n) ≤ 2^(u+3) := by
  simp only [Stub, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, pow_add, show (2:ℕ)^3 = 8 by decide]
  omega

end PathPrinting.Electrical
