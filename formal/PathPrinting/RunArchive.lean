module

public import PathPrinting.Spine
public import PathPrinting.Lineage
public import PathPrinting.Archive

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {C : Q.Calls r L} {rows : List (Row V r L)}

theorem Journal.lineage (h : Journal σ rows) (hr : C.Recorded σ rows) :
    ∃ par, h.entries.Lineage (fun i => (rows.get i).1)
      (fun i => C.choiceAt σ (rows.get i)) par := by
  classical
  have hex : ∀ i : Fin rows.length, ∃ p : Option (Fin rows.length),
      (p = none ↔ (rows.get i).1 = []) ∧
      ∀ j, p = some j → (h.entries.net j).Reachable (h.entries.pin j) (h.entries.pin i) ∧
        ∃ rem, (rows.get i).1 = ⟨rem,C.choiceAt σ (rows.get j)⟩ :: (rows.get j).1 := by
    intro i
    have hs := hr (rows.get i) (List.get_mem rows i)
    cases he : rows.get i with
    | mk s x =>
      rw [he] at hs
      cases hs with
      | nil =>
        refine ⟨none, ?_, ?_⟩ <;> simp
      | @cons u z s n prev mem near lo hi =>
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
        refine ⟨some j, ?_, ?_⟩
        · simp
        · intro k hk
          have : j = k := Option.some.inj hk
          subst k
          constructor
          · change (Q.graph σ (rows.get j).2 (rows.get j).1.length).Reachable
              (rows.get j).2 (rows.get i).2
            rw [hj, he]
            exact near
          · rw [hj]
            exact ⟨n,rfl⟩
  let par i := (hex i).choose
  refine ⟨par, ⟨?_, ?_, ?_⟩⟩
  · intro i
    rfl
  · exact fun i => (hex i).choose_spec.1
  · exact fun i v => (hex i).choose_spec.2 v

theorem Journal.live (h : Journal σ rows) {c : V → ℕ}
    {p : Fin rows.length → Option (Fin rows.length)} {f : V ↪ Bits r}
    {τ : Fin L → Seed r} (D : h.entries.Archive c p f τ)
    (hl : h.entries.Lineage (fun i => (rows.get i).1) D.tag D.par)
    (ht : ∀ i, D.tag i = C.choiceAt σ (rows.get i))
    {z s} (hs : C.Spine σ rows z s) :
    s = [] ∨ ∃ i, D.Live i s ∧ (h.entries.net i).Reachable (h.entries.pin i) z := by
  classical
  induction hs with
  | nil => exact .inl rfl
  | @cons u z s n prev mem near lo hi ih =>
    obtain ⟨i,hirow⟩ := List.mem_iff_get.mp mem
    have htag : D.tag i = C.choiceAt σ (s,u) := by rw [ht,hirow]
    have hnear : (h.entries.net i).Reachable (h.entries.pin i) z := by
      change (Q.graph σ (rows.get i).2 (rows.get i).1.length).Reachable (rows.get i).2 z
      rw [hirow]
      exact near
    right
    refine ⟨i, ?_, hnear⟩
    cases ih with
    | inl hs =>
      have hpar : D.par i = none := (hl.root i).mpr (by rw [hirow]; exact hs)
      simpa [htag, hs] using (Entries.Archive.Live.root (D := D) hpar hi)
    | inr ih =>
      obtain ⟨j,hj,hju⟩ := ih
      have hsne : s ≠ [] := by
        intro hz
        subst s
        cases hj
      have hparne : D.par i ≠ none := fun hh => hsne (by
        have hh' := (hl.root i).mp hh
        rw [hirow] at hh'
        exact hh')
      obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp hparne
      obtain ⟨hku,rem,hstack⟩ := hl.step i k hk
      have hlevel : h.entries.level k = h.entries.level j := by
        apply Fin.ext
        have hdepth := hj.depth
        have hd := hl.depth k
        simp only [hirow] at hstack
        have : s.length = (rows.get k).1.length + 1 := by rw [hstack]; rfl
        omega
      have hreach : (h.entries.net k).Reachable (h.entries.pin k) (h.entries.pin j) := by
        have hku' : (h.entries.net k).Reachable (h.entries.pin k) u := by
          change (h.entries.net k).Reachable (h.entries.pin k) (rows.get i).2 at hku
          rw [hirow] at hku
          exact hku
        have hju' : (h.entries.net k).Reachable (h.entries.pin j) u := by
          have eq := Q.graph_eq σ _ hku'
          -- The two pins both reach u at the same level.
          have eq' := Q.graph_eq σ _ hju
          have : h.entries.net j = h.entries.net k := by
            unfold Entries.net
            rw [← hlevel] at eq' ⊢
            exact eq'.trans eq.symm
          simpa [this] using hju
        exact hku'.trans hju'.symm
      have hkj := h.entries.unique k j hlevel hreach
      subst k
      simpa [htag] using (Entries.Archive.Live.push hj hk hi)

end PathPrinting.Forest.CutPlan
