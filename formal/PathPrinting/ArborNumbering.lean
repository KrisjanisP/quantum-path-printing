module

public import PathPrinting.ArborLaw
public import PathPrinting.IndexAdapters

@[expose] public section
namespace PathPrinting.Forest.Arbor

open Hash

theorem numberedNameWidth (n : ℕ) :
    Nat.clog 2 (Fintype.card (Fin n)) ≤ names (Fin n) := by
  change Nat.clog 2 (Fintype.card (Fin n)) ≤ Direction.width (Fintype.card (Fin n))
  unfold Direction.width
  omega

/-- Little-endian vertex names, zero above the bits of the input number. -/
def numberedLabels (n : ℕ) : Fin n ↪ Bits (names (Fin n)) :=
  (Fin.castLEEmb (Physical.naming n)).trans (padNumber _ (numberedNameWidth n))

theorem numberedLabels_rank (n : ℕ) (x : Fin n) :
    (ranks _ (numberedLabels n x)).val = x.val :=
  padNumber_rank _ (numberedNameWidth n) (Fin.castLE (Physical.naming n) x)

theorem numberedLabels_eq (n : ℕ) : numberedLabels n = vertexLabels (Fin n) := by
  apply Function.Embedding.ext
  intro x
  apply (ranks _).injective
  apply Fin.ext
  rw [numberedLabels_rank, vertexLabels_rank, vertexNumber_fin]

/-- The public data, with labels, packings and rank decoding executable. -/
def numberedSetup {n : ℕ} (s t : Fin n)
    (hu : 0 < Nat.clog 2 (Fintype.card (Fin n))) : Setup (Fin n) :=
  let e := tapeLayouts (Fintype.card (Fin n)) hu
  ⟨s,t,numberedLabels n,e.1,e.2,decodeRank n,by
    rw [numberedLabels_eq]
    exact decodeRank_eq n⟩

theorem numberedSetup_eq {n : ℕ} (s t : Fin n)
    (hu : 0 < Nat.clog 2 (Fintype.card (Fin n))) :
    numberedSetup s t hu = numbered s t hu := by
  let e := tapeLayouts (Fintype.card (Fin n)) hu
  let Labels := {f : Fin n ↪ Bits (names (Fin n)) // ∀ r, decodeRank n r = unrank f r}
  let mk (f : Labels) : Setup (Fin n) := ⟨s,t,f.1,e.1,e.2,decodeRank n,f.2⟩
  have hd : ∀ r, decodeRank n r = unrank (numberedLabels n) r := by
    rw [numberedLabels_eq]
    exact decodeRank_eq n
  have hf : (⟨numberedLabels n,hd⟩ : Labels) = ⟨vertexLabels (Fin n),decodeRank_eq n⟩ :=
    Subtype.ext (numberedLabels_eq n)
  exact congrArg mk hf

end PathPrinting.Forest.Arbor

namespace PathPrinting.Forest.Search

/-- Orient every wire from the smaller numbered endpoint to the larger one. -/
def numberedNet {n : ℕ} (D : SimpleGraph (Fin n)) : Flow.Net (Fin n) D.edgeSet :=
  ⟨fun e => (sortedEnds e.val).1,fun e => (sortedEnds e.val).2⟩

theorem numberedNet_eq {n : ℕ} (D : SimpleGraph (Fin n)) : numberedNet D = net D := by
  unfold numberedNet net
  exact congrArg (fun f : Sym2 (Fin n) → Fin n × Fin n =>
    Flow.Net.mk (E := D.edgeSet) (fun e => (f e.val).1) (fun e => (f e.val).2))
    (funext fun e => (namedEnds_sorted e).symm)

end PathPrinting.Forest.Search
