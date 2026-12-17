module

public import PathPrinting.Dispatch

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Dispatch

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}
  {hr : G.Reachable s t} {c : V → ℕ} {r : Dispatch V a}
  {x : StreamState V a} {m w l : ℕ} {o : Option (Tick V (StreamState V a))}

/-- A supported path through the selected table, counting the halt and
the initial uniform draw exactly when a retry is waiting for a pair. -/
def Journey (r : Dispatch V a) (x : StreamState V a) (m : ℕ)
    (o : Option (Tick V (StreamState V a))) (w l : ℕ) : Prop :=
  ∃ z : ChoiceAt x, offered (streamDraw x) z ∧
    ∃ n, let M := r.table x (balance V m) z
         M.Trip M.init o w n ∧ l = n + (streamDraw x).toNat

theorem Realizes.journeys (h : r.Realizes hr c) (x : StreamState V a) (m : ℕ)
    (hm : m < budgetRange V) (o : Option (Tick V (StreamState V a))) (w : ℕ) :
    (o,w) ∈ (r.step x m).support ↔ ∃ l, r.Journey x m o w l := by
  obtain ⟨f,he,hf⟩ := h.at_budget x hm
  rw [h.step x m hm,he,launch_timeout,launch_support]
  constructor
  · rintro ⟨z,hz,ho⟩
    obtain ⟨n,hn⟩ := ((hf z).trips o w).1.mp ho
    exact ⟨_,z,hz,n,hn,rfl⟩
  · rintro ⟨l,z,hz,n,ht,_⟩
    exact ⟨z,hz,((hf z).trips o w).1.mpr ⟨n,ht⟩⟩

theorem Journey.cost (j : r.Journey x m o w l) (h : r.Realizes hr c)
    (hm : m < budgetRange V) : l ≤ w+1+(streamDraw x).toNat ∧ w ≤ m := by
  obtain ⟨_,_,hf⟩ := h.at_budget x hm
  obtain ⟨z,_,n,ht,rfl⟩ := j
  obtain ⟨hn,hw⟩ := ((hf z).trips o w).2 n ht
  exact ⟨Nat.add_le_add_right hn _,hw⟩

theorem Journey.in_timeout (j : r.Journey x m o w l) (h : r.Realizes hr c)
    (hm : m < budgetRange V) : (o,w) ∈ ((streamStep hr a c x).timeout m).support := by
  rw [← h.step x m hm]
  exact (h.journeys x m hm o w).mpr ⟨l,j⟩

end PathPrinting.Forest.Dispatch
