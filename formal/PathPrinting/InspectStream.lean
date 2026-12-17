module

public import PathPrinting.InspectReplay
public import PathPrinting.InspectAmount

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph Paid

variable {V : Type} [DecidableEq V] {T D G : SimpleGraph V} {a b s t : V}
    {g : Gauge V} {p : T.Walk a b} {n : ℕ} {w ρ : ℕ → V → ℝ}

namespace Gauge

theorem plays (h : Along g n p w ρ) :
    Plays g.replay [g.beginAt n a b] p.support.tail (span g.budget n p.length)
      (g.due w n p) (g.due ρ n p) := by
  induction n generalizing a b with
  | zero =>
    have he := h.simple.nil_iff_eq.mp h.nil
    subst b
    have hp := h.nil.eq_nil
    subst p
    have hs : Plays g.replay [g.beginAt 0 a a] [] 1 0 0 :=
      Plays.empty.silent fun _ => rfl
    exact hs.weaken (by simp [span]) (due_nonneg h.cost _ _ _) (due_nonneg h.risk _ _ _)
  | succ j ih =>
    obtain ⟨hb,hs⟩ := h.levels j j.lt_succ_self p p.isSubwalk_rfl h.top
    rw [due_step h.top,due_step h.top]
    have hl : Subplays g j p w ρ :=
      fun _ _ _ hq ht => ih (h.down j.le_succ hq ht)
    apply (play_row h.mono h.cost h.risk h.simple hb le_rfl hs hl).weaken _ le_rfl le_rfl
    unfold portion span
    rw [Nat.succ_mul,add_assoc,add_mul]
    nlinarith

theorem replay_meets (h : Along g n p w ρ) {k : ℕ} (hk : span g.budget n p.length+1 ≤ k) :
    Meets (g.replay.run k [g.beginAt n a b]) (· = (true,p.support.tail))
      (g.due w n p) (g.due ρ n p) :=
  (plays h).run rfl k hk

variable [Fintype V]

/-- This tick allowance uses just the public vertex count and the
two dimensions of the scan, including when a probe is wrong. -/
def limit (g : Gauge V) (n : ℕ) := (n*(2*g.budget+1)+1)*Fintype.card V+1

def print (g : Gauge V) (n : ℕ) (a b : V) :=
  g.replay.run (g.limit n) [g.beginAt n a b]

theorem print_meets (h : Along g n p w ρ) :
    Meets (g.print n a b) (· = (true,p.support.tail)) (g.due w n p) (g.due ρ n p) :=
  replay_meets h (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.simple.length_lt) _)

end Gauge

omit [DecidableEq V] in
theorem Loose.peel [Finite V] {S : Set V} {k : ℕ} {es : List (Sym2 V)} {e : Sym2 V}
    (h : Loose D p e) (hw : Bounded (core G s t) k) (hs : Block (core G s t) S)
    (hp : Peel G S es) (he : D = G.deleteEdges {f | f ∈ es})
    (ha : a ∈ S) (hb : b ∈ S) (ht : T ≤ D) (hq : p.IsPath) :
    Peel G S (e :: es) ∧ es.length < k := by
  subst D
  obtain ⟨hm,u,v,rfl,hr⟩ := h
  have stay := hs.stays (ht.trans (G.deleteEdges_le _)) ha hb hq
  have hadj : T.Adj u v := p.edges_subset_edgeSet hm
  have hnext := hp.cons (ht hadj) (stay u (p.fst_mem_support_of_mem_edges hm))
    (stay v (p.snd_mem_support_of_mem_edges hm)) hr
  exact ⟨hnext,Nat.lt_of_succ_le (hw.restarts hs hnext)⟩

end PathPrinting.Blocks.Inspection
