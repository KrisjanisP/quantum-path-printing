module

public import PathPrinting.BandProfile

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {F : G.edgeSet → ℝ} {f : V → ℝ}

def voltage (p : G.Walk x y) (f : V → ℝ) (i : ℕ) := f x - f (p.getVert i)

theorem voltage_profile (hor : IsOrientation G N) (hp : p.IsPath)
    (hF : Electric N x y F) (hf : F = grad N f) :
    Profile (voltage p f) p.length (energy F) := by
  constructor
  · simp [voltage]
  · simpa [voltage] using potential_diff_eq_energy hF.1 (fun e => Or.inr (congrFun hf e))
  · intro i j hij hj
    obtain ⟨q,hq,hl⟩ := segment_exists p hij hj
    have h := subwalk_voltage_bounds N hor p hp hF f hf q hq
    rw [hl,Nat.cast_sub hij] at h
    unfold voltage
    constructor <;> linarith

/-- The proof's positions are absent from the sample space. This set
is used only to lower bound the chance that the endpoint test passes. -/
def portion (p : G.Walk x y) (i j : ℕ) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => e.val ∈ p.edges ∧
    ∃ k, i ≤ k ∧ k < j ∧ s(p.getVert k, p.getVert (k+1)) = e.val

def endpoint (N : Net V G.edgeSet) (e : G.edgeSet) (b : Bool) :=
  if b then N.tail e else N.head e

omit [Fintype V] in
theorem endpoint_at (hor : IsOrientation G N) (e : G.edgeSet) (b : Bool)
    {k : ℕ} (he : s(p.getVert k, p.getVert (k+1)) = e.val) :
    endpoint N e b = p.getVert k ∨ endpoint N e b = p.getVert (k+1) := by
  have h := (hor e).trans he.symm
  rcases (Sym2.mk_eq_mk_iff (p := (N.tail e,N.head e))
    (q := (p.getVert k,p.getVert (k+1)))).mp h with h | h <;>
    cases b <;> simp [endpoint, Prod.mk.injEq] at * <;> tauto

theorem portion_endpoint (hor : IsOrientation G N) {i j : ℕ} {e : G.edgeSet}
    (he : e ∈ portion p i j) (b : Bool) :
    e.val ∈ p.edges ∧ ∃ k, i ≤ k ∧ k ≤ j ∧ endpoint N e b = p.getVert k := by
  classical
  obtain ⟨hp,k,hk,hk',he'⟩ := (Finset.mem_filter.mp he).2
  refine ⟨hp,?_⟩
  rcases endpoint_at hor e b he' with h|h
  · exact ⟨k,hk,hk'.le,h⟩
  · exact ⟨k+1,by omega,hk',h⟩

theorem portion_covers (hp : p.length = G.dist x y)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (q : G.Walk (p.getVert i) (p.getVert j)) (hq : q.IsSubwalk p)
    (hl : q.length = j-i) {e : G.edgeSet} (he : e.val ∈ q.edges) :
    e ∈ portion p i j := by
  classical
  obtain ⟨k,hk,hke⟩ := edge_index q he
  rw [segment_vertex p hp hij hj q hq rfl rfl hk.le,
      segment_vertex p hp hij hj q hq rfl rfl (show k+1 ≤ q.length from hk)] at hke
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq.edges_subset he,i+k,by omega,
    by omega,by simpa only [Nat.add_assoc] using hke⟩

end PathPrinting.Electrical
