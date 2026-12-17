module

public import PathPrinting.Dispatch

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

variable {V A : Type} [Fintype V] {a F B : ℕ}

def saveToken : (b : Bool) → Token A b → Option A
  | false, _ => none
  | true, z => some z

theorem save_injective (b : Bool) : Function.Injective (saveToken (A := A) b) := by
  cases b
  · rintro ⟨⟩ ⟨⟩ _
    rfl
  · exact fun _ _ h => Option.some.inj h

abbrev Inside (x : StreamState V a) (B : ℕ) :=
  ChoiceAt x × Register (dispatchBits (Fintype.card V) a) × Fin (B+1)

/-- At a boundary store the stream control, fuel and current budget.
Inside a tick retain those same fields and add only the selected token,
table register and local balance. -/
abbrev Frame (V : Type) [Fintype V] (a F B : ℕ) :=
  (x : StreamState V a) × Fin (F+1) × Fin (B+1) × Option (Inside x B)

def saveInside (x : StreamState V a) (y : Inside x B) :=
  (saveToken (A := PairSlot V a) (streamDraw x) y.1,y.2)

theorem saveInside_injective (x : StreamState V a) :
    Function.Injective (saveInside (B := B) x) := by
  rintro ⟨z,u⟩ ⟨z',u'⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact Prod.ext (save_injective _ h₁) h₂

abbrev Live (V : Type) [Fintype V] (a K M : ℕ) :=
  Frame V a (streamFuel (Fintype.card V)) (powerCutoff (Fintype.card V) K M)

def save (K M : ℕ) (u : Live V a K M) : DispatchState V a K M :=
  ((u.1,u.2.1,u.2.2.1,none),u.2.2.2.map (saveInside u.1))

theorem save_frame (K M : ℕ) : Function.Injective (save (V := V) (a := a) K M) := by
  rintro ⟨x,k,m,t⟩ ⟨y,j,i,s⟩ h
  simp only [save,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl,rfl,_⟩,ht⟩ := h
  have : t = s := Option.map_injective (saveInside_injective x) ht
  rw [this]

theorem live_bits {G : SimpleGraph V} {s t : V} (p : G.Walk s t) (a K M : ℕ)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    Nonempty (Live V a K M ↪ Register (dispatchWidth a * Nat.clog 2 (Fintype.card V))) := by
  obtain ⟨key⟩ := dispatch_bits p a K M ha hk hm
  exact ⟨Function.Embedding.trans ⟨save K M,save_frame K M⟩ key⟩

end PathPrinting.Forest.Dispatch
