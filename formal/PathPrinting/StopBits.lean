module

public import PathPrinting.FlatRegister

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

variable {V : Type} [Fintype V] {a : ℕ}

def saveIndexed (K M : ℕ) (key : Fin (Fintype.card V+1) ↪ Option V)
    (u : Fin (Fintype.card V+1) × Live V a K M) : DispatchState V a K M :=
  ((u.2.1,u.2.2.1,u.2.2.2.1,key u.1),u.2.2.2.2.map (saveInside u.2.1))

theorem saveIndexed_injective (K M : ℕ) (key : Fin (Fintype.card V+1) ↪ Option V) :
    Function.Injective (saveIndexed (a := a) K M key) := by
  rintro ⟨i,x,k,m,t⟩ ⟨j,y,l,n,s⟩ h
  simp only [saveIndexed,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl,rfl,hkey⟩,ht⟩ := h
  have hij := key.injective hkey
  have hts : t = s := Option.map_injective (saveInside_injective x) ht
  subst j
  rw [hts]

theorem indexed_bits {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) (a K M : ℕ)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hk : K ≤ Fintype.card V) (hm : M ≤ 2*(Fintype.card V)^2) :
    Nonempty ((Fin (Fintype.card V+1) × Live V a K M) ↪ Store V a) := by
  obtain ⟨key⟩ : Nonempty (Fin (Fintype.card V+1) ↪ Option V) := by
    apply Function.Embedding.nonempty_of_card_le
    simp
  obtain ⟨encode⟩ := dispatch_bits p a K M ha hk hm
  exact ⟨Function.Embedding.trans ⟨saveIndexed K M key, saveIndexed_injective K M key⟩ encode⟩

end PathPrinting.Forest.Dispatch
