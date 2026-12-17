module

public import PathPrinting.Packing
public import PathPrinting.Maximum
public import PathPrinting.Shells
public import PathPrinting.LocalComponent

@[expose] public section
noncomputable section
namespace PathPrinting.Locality
open SimpleGraph PathEnergy

/-- An interval of a walk with n steps. Edge positions are in [left,right). -/
structure Span (n : ℕ) where
  left : ℕ
  right : ℕ
  lt : left < right
  bound : right ≤ n
  deriving DecidableEq

def Span.len {n : ℕ} (I : Span n) := I.right - I.left

lemma Span.pos {n : ℕ} (I : Span n) : 0 < I.len := Nat.sub_pos_of_lt I.lt

/-- Shared endpoints are allowed. -/
def Separate {n : ℕ} (s : Finset (Span n)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.right ≤ j.left ∨ j.right ≤ i.left

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

/-- Pin the path values and fix all other components at zero. -/
def boundary (q : G.Walk x y) : Set V := {v | v ∈ q.support ∨ ¬G.Reachable x v}

structure Seed (q : G.Walk x y) (I : Span q.length) (A : ℕ) (E : ℝ) (g : V → ℝ) : Prop where
  range : ∀ v, g v ∈ Set.Icc (0:ℝ) 1
  outside : ∀ v, ¬G.Reachable x v → g v = 0
  center : g (q.getVert I.left) = 1
  far : ∀ k, k ≤ q.length → A * I.len ≤ gap I.left k → g (q.getVert k) = 0
  budget : energy G g ≤ E
  minimum : PinnedMin G (boundary q) g

variable {q : G.Walk x y} {γ : ℝ}

lemma seed_exists (hq : q.IsPath) (h : Resists q γ) (I : Span q.length) (hγ : 0 < γ)
    {B M : ℕ} (hB : 0 < B) (hM : 0 < M) (hscale : 4 ≤ γ*B) :
    ∃ g, Seed q I (B*M) (16/(γ*((M*I.len:ℕ):ℝ))) g := by
  classical
  obtain ⟨f,hf,hx,he,hz⟩ := path_barrier hq h (I.lt.le.trans I.bound)
    hγ hB hscale (Nat.mul_pos hM I.pos)
  let u := Slots.cut G x f
  have hu (v : V) : u v ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hr : G.Reachable x v
    · simpa [u,Slots.cut,hr] using hf v
    · simp [u,Slots.cut,hr]
  obtain ⟨g,hg,hgu,hge,hmin⟩ := pinned_exists G (boundary q) u hu
  have hgf (k : ℕ) (hk : k ≤ q.length) : g (q.getVert k) = f (q.getVert k) := by
    have hv := Walk.mem_support_iff_exists_getVert.mpr ⟨k, rfl, hk⟩
    rw [hgu _ (Or.inl hv)]
    simp [u,Slots.cut,(q.take k).reachable]
  refine ⟨g,hg,?_,(hgf _ (I.lt.le.trans I.bound)).trans hx,?_,
    hge.trans ((Slots.cut_energy_le G x f).trans he),hmin⟩
  · intro v hv
    rw [hgu v (Or.inr hv)]
    simp [u,Slots.cut,hv]
  · intro k hk hgap
    rw [hgf k hk]
    exact hz k ⟨hk,by rwa [← Nat.mul_assoc]⟩

/-- An interval uses only its own scale to decide how far its path
boundary can extend. The sum bound applies on and off the path. -/
theorem seed_overlap (hq : q.IsPath) (A : ℕ) (E : Span q.length → ℝ)
    (g : Span q.length → V → ℝ) (hg : ∀ I, Seed q I A (E I) (g I))
    (s : Finset (Span q.length)) (hs : Separate s) :
    ∀ v, (∑ I ∈ s, g I v) ≤ (((Nat.log 2 (Fintype.card V)+1)*(4*A+1) : ℕ) : ℝ) := by
  classical
  apply pinned_sum G (boundary q) _ s g _ (fun I _ => (hg I).minimum)
  · intro v hv
    rcases hv with hv | hv
    · obtain ⟨k,rfl,hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      let t := s.filter (fun I => gap I.left k < A * I.len)
      have hts : t ⊆ s := Finset.filter_subset _ _
      have hsum : ∑ I ∈ s, g I (q.getVert k) = ∑ I ∈ t, g I (q.getVert k) := by
        symm
        apply Finset.sum_subset hts
        intro I hI hI'
        apply (hg I).far k hk
        exact le_of_not_gt (fun he => hI' (Finset.mem_filter.mpr ⟨hI,he⟩))
      have ht := packing t Span.left Span.right (Fintype.card V) A k
        (fun I _ => I.lt) (fun I _ => I.bound.trans hq.length_lt.le)
        (fun I hI J hJ => hs I (hts hI) J (hts hJ)) (by
          intro I hI
          have hc := (Finset.mem_filter.mp hI).2
          unfold gap Span.len at hc
          omega)
      rw [hsum]
      calc
        _ ≤ ∑ _I ∈ t, (1:ℝ) := Finset.sum_le_sum (fun I _ => ((hg I).range _).2)
        _ = (t.card : ℝ) := by simp
        _ ≤ _ := by exact_mod_cast ht
    · have hzero : (∑ I ∈ s, g I v) = 0 :=
        Finset.sum_eq_zero (fun I _ => (hg I).outside v hv)
      rw [hzero]
      exact Nat.cast_nonneg _
  · intro v
    by_cases hv : G.Reachable x v
    · exact ⟨x,Or.inl q.start_mem_support,hv⟩
    · exact ⟨v,Or.inr hv,Reachable.rfl⟩

end PathPrinting.Locality
