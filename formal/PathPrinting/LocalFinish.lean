module

public import PathPrinting.MatrixLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Physical
variable {K n D : ℕ} {hk : K < n}

open Classical in
/-- Sum the halting probabilities of all accepted output strings.
A witness walk is not supplied to the algorithm. -/
def anyPath (G : SimpleGraph (Fin n)) (s t : Fin n) (p : List (Fin n) → ℝ) : ℝ :=
  ∑' w, if ∃ q : G.Walk s t, q.IsPath ∧ q.support = w then p w else 0

theorem anyPath_eq {G : SimpleGraph (Fin n)} {s t : Fin n}
    (hG : G.IsAcyclic) {q : G.Walk s t} (hq : q.IsPath) (p : List (Fin n) → ℝ) :
    anyPath G s t p = p q.support := by
  classical
  rw [anyPath,tsum_eq_single q.support]
  · exact ite_eq_left ⟨q,hq,rfl⟩
  · intro w hw
    apply ite_eq_right
    rintro ⟨a,ha,rfl⟩
    have he : a = q := Subtype.mk.inj ((hG.subsingleton_path s t).elim ⟨a,ha⟩ ⟨q,hq⟩)
    exact hw (he ▸ rfl)

theorem Instance.accepted {G : SimpleGraph (Fin n)} {s t : Fin n}
    (hG : Instance G s t K) {p : List (Fin n) → ℝ} (h : 2/3 ≤ anyPath G s t p) :
    ∃ q : G.Walk s t, q.IsPath ∧ 2/3 ≤ p q.support := by
  obtain ⟨q,hq⟩ := hG.2.2.2.1.exists_isPath
  rw [anyPath_eq hG.1 hq] at h
  exact ⟨q,hq,h⟩

def AnyLists (hk : K < n) (p : (Request n 2 → Neighbor n) → List (Fin n) → ℝ) : Prop :=
  ∀ G, Instance G (first hk) (last hk) K → ∀ L : Lists G 2, Packed L →
    2/3 ≤ anyPath G (first hk) (last hk) (p (lists L))

def AnySlots (hk : K < n) (D : ℕ)
    (p : (Request n (width D) → Reply n (width D)) → List (Fin n) → ℝ) : Prop :=
  ∀ G, Instance G (first hk) (last hk) K → ∀ P : Ports G (width D), Padded P D →
    2/3 ≤ anyPath G (first hk) (last hk) (p (slots P))

def AnyMatrix (hk : K < n) (p : (Fin n × Fin n → Word 1) → List (Fin n) → ℝ) : Prop :=
  ∀ G, Instance G (first hk) (last hk) K →
    2/3 ≤ anyPath G (first hk) (last hk) (p (matrixRaw G))

theorem AnyLists.transfer {p q} (h : AnyLists hk p)
    (hs : ∀ o w, 2/3 ≤ p o w → q o w) : PrintsLists hk q := by
  intro G hG L hL
  obtain ⟨w,hw,ha⟩ := hG.accepted (h G hG L hL)
  exact ⟨w,hw,hs _ _ ha⟩

theorem AnySlots.transfer {p q} (h : AnySlots hk D p)
    (hs : ∀ o w, 2/3 ≤ p o w → q o w) : PrintsSlots hk D q := by
  intro G hG P hP
  obtain ⟨w,hw,ha⟩ := hG.accepted (h G hG P hP)
  exact ⟨w,hw,hs _ _ ha⟩

theorem AnyMatrix.transfer {p q} (h : AnyMatrix hk p)
    (hs : ∀ o w, 2/3 ≤ p o w → q o w) : PrintsMatrix hk q := by
  intro G hG
  obtain ⟨w,hw,ha⟩ := hG.accepted (h G hG)
  exact ⟨w,hw,hs _ _ ha⟩

end PathPrinting.Hidden
