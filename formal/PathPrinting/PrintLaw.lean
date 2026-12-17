module

public import PathPrinting.ContestTransfer
public import PathPrinting.PrintFuel

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Paid

variable {V I : Type} [DecidableEq V] {D : SimpleGraph V} {x y : V}
  {read : Fetch V I} {R : Rules} {slots : List I}

/-- The slot reported to the verifier is found in the current fetch.
It is the original slot, even in a deeply filtered graph. -/
def locate (slots : List I) (read : Fetch V I) : Option (V × V) → Option (Arrow V I)
  | none => none
  | some (u,v) =>
    (slots.find? fun i => decide (read u i = some v)).map (fun i => ⟨u,i,v⟩)

theorem Chosen.locate_ok {z : Option (V × V)} (h : Chosen D x y R z)
    (hr : Represents D read) (hs : ∀ i, i ∈ slots) :
    ∃ a : Arrow V I, locate slots read z = some a ∧ read a.src a.slot = some a.dst ∧
      Split D x y R (a.src,a.dst) := by
  obtain ⟨⟨u,v⟩,rfl,hq⟩ := h
  have adj : D.Adj u v := by
    obtain ⟨q,_,k,⟨hk,hu,hv⟩,_⟩ := hq
    simpa only [hu,hv] using q.adj_getVert_succ hk
  obtain ⟨i,hi⟩ := (hr _ _).mp adj
  let f := fun j => decide (read u j = some v)
  have hex : (slots.find? f).isSome = true := List.find?_isSome.mpr
    ⟨i,hs i,by simp [f,hi]⟩
  cases he : slots.find? f with
  | none => simp [he] at hex
  | some j =>
    have hj : read u j = some v := of_decide_eq_true (List.find?_some (p := f) he)
    exact ⟨⟨u,j,v⟩,congrArg (Option.map (fun k => Arrow.mk u k v)) he,hj,hq⟩

namespace Scheme
variable [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {w : D.Walk x y} {c : V → ℕ} {β μ a M δ ε : ℝ} {C : Scheme}
  {S : Type} {r : Runner V I S}

def choose (C : Scheme) (G : SimpleGraph V) (c : V → ℕ) (slots : List I)
    (D : SimpleGraph V) (read : Fetch V I) (x y : V) (r : Runner V I S) :=
  (C.A.online G D c x y C.R read r (C.issue G c x y)).send (locate slots read)

theorem Sound.choose_ok (h : C.Sound p c β μ a M δ) (hw : TrueCall G s t w μ)
    (he : δ ≤ ε) (hr : C.Backed G c a D read x y r (C.A.dryRisk ε)) (hl : 0 < w.length)
    (hs : Represents D read) (hi : ∀ i, i ∈ slots) :
    Ensures (C.choose G c slots D read x y r) (fun z t =>
      (∃ b, z = some b ∧ read b.src b.slot = some b.dst ∧ Split D x y C.R (b.src,b.dst)) ∧
      t + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y) ε := by
  apply (h.select hw he hr hl hs).send
  exact fun _ _ ht => ⟨ht.1.locate_ok hs hi,ht.2⟩

end Scheme
end PathPrinting.Electrical
