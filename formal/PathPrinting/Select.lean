module

public import PathPrinting.Bisect
public import PathPrinting.SideLengths
public import PathPrinting.VerifyEdge

@[expose] public section
namespace PathPrinting.Forest

open SimpleGraph GraphFlow

/-- Inspect a stream in order, stopping at the first successful check. -/
def retry {X Y : Type*} (check : X → Option Y) : ℕ → (ℕ → X) → Option Y
  | 0, _ => none
  | k+1, ω => match check (ω 0) with
    | none => retry check k (fun i => ω (i+1))
    | some y => some y

theorem retry_spec {X Y : Type*} (check : X → Option Y) (S : Set X)
    (R : Option Y → Prop) (hnone : ¬ R none)
    (hc : ∀ x, (check x = none ∧ x ∉ S) ∨ R (check x))
    (k : ℕ) (ω : ℕ → X) (hh : ∃ i < k, ω i ∈ S) : R (retry check k ω) := by
  induction k generalizing ω with
  | zero => simp at hh
  | succ k ih =>
    rw [retry]
    cases h : check (ω 0) with
    | some y =>
      rcases hc (ω 0) with ⟨hn,_⟩ | hs
      · simp [h] at hn
      · rw [h] at hs
        exact hs
    | none =>
      rcases hc (ω 0) with ⟨_,hn⟩ | hs
      · apply ih
        obtain ⟨i,hi,hm⟩ := hh
        cases i with
        | zero => contradiction
        | succ i => exact ⟨i,by omega,hm⟩
      · exact (hnone (h ▸ hs)).elim

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

def middleEvent (p : G.Walk x y) : Set (Option G.edgeSet) :=
  some '' (↑(middle p) : Set G.edgeSet)

/-- Only use lengths after testing membership and orienting the sample. -/
def consider (N : Flow.Net V G.edgeSet) (x y : V)
    (connected : G.edgeSet → V → Bool) (len : V → V → ℝ) :
    Option G.edgeSet → Option (V × V)
  | none => none
  | some e => (orient N y connected e).bind fun uv =>
    if 5*len x uv.1 ≤ 4*len x y ∧ 5*len uv.2 y ≤ 4*len x y then some uv else none

def AccurateSides (p : G.Walk x y) (len : V → V → ℝ) : Prop :=
  ∀ ⦃a b⦄ (w : G.Walk a b), w.IsSubwalk p →
    |len a b - w.length| ≤ (p.length:ℝ)/100

theorem consider_spec (hG : G.IsAcyclic) (p : G.Walk x y) (hp : p.IsPath)
    (hpos : 0 < p.length) (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    (connected : G.edgeSet → V → Bool)
    (hc : ∀ e v, connected e v = true ↔ (G.deleteEdges {e.val}).Reachable x v)
    (len : V → V → ℝ) (hl : AccurateSides p len) (d : Option G.edgeSet) :
    (consider N x y connected len d = none ∧ d ∉ middleEvent p) ∨
      GoodSplit p (consider N x y connected len d) := by
  classical
  cases d with
  | none => exact Or.inl ⟨rfl, by simp [middleEvent]⟩
  | some e =>
    rw [consider]
    have hmem : some e ∈ middleEvent p ↔ e ∈ middle p := by simp [middleEvent]
    rcases orient_correct hG p hp N hN connected e (hc _ _) (fun _ => hc _ _) with
      ⟨hn,ha⟩ | ⟨u,v,l,r,h,ho,he,hp'⟩
    · rw [hn]
      exact Or.inl ⟨rfl, fun hm => ha (middle_step p e (hmem.mp hm)).1⟩
    have hleft : l.IsSubwalk p := ⟨.nil,Walk.cons h r,by simpa using hp'⟩
    have hright : r.IsSubwalk p :=
      (r.isSubwalk_cons h).trans ⟨l,.nil,by simpa using hp'⟩
    have h0 : (0:ℝ) < p.length := by exact_mod_cast hpos
    have ht := hl p p.isSubwalk_rfl
    have hL := balance_test h0 ht (hl l hleft)
    have hR := balance_test h0 ht (hl r hright)
    simp only [ho, Option.bind_some]
    split
    · rename_i hpass
      exact Or.inr ⟨u,v,l,r,h,rfl,hp',by exact_mod_cast hL.2 hpass.1,
        by exact_mod_cast hR.2 hpass.2⟩
    · rename_i hfail
      refine Or.inl ⟨rfl,fun hm => hfail ?_⟩
      have hb := (middle_step p e (hmem.mp hm)).2
      rw [he] at hb
      obtain ⟨hl',hr'⟩ := balanced_sides p (forest_dist hG p hp) l h r hp' hb
      exact ⟨hL.1 (by exact_mod_cast hl'),hR.1 (by exact_mod_cast hr')⟩

end
end PathPrinting.Forest
