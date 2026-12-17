module

public import PathPrinting.PortalRows

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset Paid
variable {V X : Type} [LinearOrder V] {G : SimpleGraph V} {a b u : V}
    {es : List (Sym2 V)} {H : ℕ} {W Z : Finset V} {t r : Table V X} {R : Replay V X}

/-- Take the least vertex among all least-score unsettled labels. -/
def pick (Z W : Finset V) (t : Table V X) (fallback : V) : V :=
  let S := Z \ W
  if h : S.Nonempty then
    let scores := S.image (fun v => (t v).score)
    let d := scores.min' (h.image _)
    (S.filter (fun v => (t v).score = d)).min' (by
      obtain ⟨v,hv,he⟩ := mem_image.mp (scores.min'_mem (h.image _))
      exact ⟨v,mem_filter.mpr ⟨hv,he⟩⟩)
  else fallback

theorem cheapest (t : Table V X) (hz : b ∈ Z) (hb : b ∉ W) :
    Cheapest Z W t (pick Z W t b) := by
  have h : (Z \ W).Nonempty := ⟨b,mem_sdiff.mpr ⟨hz,hb⟩⟩
  let S := Z \ W
  let scores := S.image (fun v => (t v).score)
  let d := scores.min' (h.image _)
  have hp : pick Z W t b ∈ S.filter (fun v => (t v).score = d) := by
    simp only [pick,dite_eq_left h]
    exact min'_mem _ _
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  obtain ⟨hz',hn⟩ := mem_sdiff.mp hm
  refine ⟨hz',hn,?_⟩
  intro v hv hw
  rw [he]
  exact min'_le _ _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hv,hw⟩))

def queue (Z W : Finset V) (u : V) : List V := (Z \ insert u W).sort (· ≤ ·)

theorem in_queue {v : V} : v ∈ queue Z W u ↔ v ∈ Z ∧ v ∉ insert u W := by
  rw [queue,mem_sort,mem_sdiff]

theorem queue_length (Z W : Finset V) (u : V) : (queue Z W u).length ≤ Z.card := by
  rw [queue,length_sort]
  exact card_le_card sdiff_subset

theorem Ready.advance (h : Ready G a b es H W R t)
    (h' : Change G a b es H (insert u W) R u (queue (points a b es) W u) t r) :
    Ready G a b es H (insert u W) R r := by
  refine ⟨h'.1,?_⟩
  intro x hx v hv hn
  rcases mem_insert.mp hx with rfl|hx
  · exact h'.2.2 _ (in_queue.mpr ⟨hv,hn⟩)
  · exact (h.paid x hx v hv (fun hw => hn (mem_insert_of_mem hw))).mono h'.2.1

end PathPrinting.Blocks.Portal
