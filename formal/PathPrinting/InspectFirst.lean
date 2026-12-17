module

public import PathPrinting.KruskalDescent
public import PathPrinting.PayRow

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph Kruskal Paid

variable {V : Type} {T : SimpleGraph V} {a b u v : V}

def high [DecidableEq V] (key : Sym2 V → ℕ) (k : ℕ) (p : T.Walk a b) :=
  (p.edges.toFinset.filter (fun e => k ≤ key e)).card

def First (key : Sym2 V → ℕ) (k : ℕ) (p : T.Walk a b) : Option (V × V) → Prop
  | none => ∀ e ∈ p.edges, key e < k
  | some (u,v) => ∃ (l : T.Walk a u) (h : T.Adj u v) (r : T.Walk v b),
    p = l.append (r.cons h) ∧ k ≤ key s(u,v) ∧ ∀ e ∈ l.edges, key e < k

/-- Only the current prefix and its immediate successor need to
survive a left descent. Exhausting the fuel returns that successor. -/
def find [DecidableEq V] (key : Sym2 V → ℕ) (k : ℕ)
    (step : V → V → Paid (V × V)) (fuel : ℕ) (a b : V) : Paid (Option (V × V)) :=
  go fuel a b none
where
  go : ℕ → V → V → Option (V × V) → Paid (Option (V × V))
    | 0, _, _, fallback => ret fallback
    | n+1, a, b, fallback =>
      if a = b then ret fallback else (step a b).seq fun e =>
        if key s(e.1,e.2) < k then ret fallback else go n a e.1 (some e)

variable {key : Sym2 V → ℕ} {k : ℕ} {p : T.Walk a b}

section
variable [DecidableEq V]

theorem no_high (h : high key k p = 0) : First key k p none := by
  intro e he
  by_contra! hge
  have hm : e ∈ p.edges.toFinset.filter (fun e => k ≤ key e) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he,hge⟩
  exact (Finset.card_pos.mpr ⟨e,hm⟩).ne' h

private theorem high_lt_of_pivot {x y : V} {w : T.Walk x y} {e : Sym2 V}
    (hw : ∀ f ∈ w.edges, f ∈ p.edges) (hn : e ∉ w.edges)
    (hp : e ∈ p.edges) (he : k ≤ key e) :
    high key k w < high key k p := by
  unfold high
  refine (Finset.card_le_card ?_).trans_lt (Finset.card_erase_lt_of_mem
    (a := e) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp,he⟩))
  intro f hf
  obtain ⟨hf,hk⟩ := Finset.mem_filter.mp hf
  have hm := List.mem_toFinset.mp hf
  exact Finset.mem_erase.mpr
    ⟨fun h => hn (h ▸ hm),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hw _ hm),hk⟩⟩

private theorem high_left {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    (h : p = l.append (r.cons he)) (hp : p.IsPath) (hk : k ≤ key s(u,v)) :
    high key k l < high key k p := by
  have hn := hp.isTrail.edges_nodup
  rw [h,Walk.edges_append,Walk.edges_cons] at hn
  refine high_lt_of_pivot (e := s(u,v)) ?_
    (fun hm => (List.nodup_append.mp hn).2.2 _ hm _ (List.mem_cons_self ..) rfl)
    (by simp [h,Walk.edges_append,Walk.edges_cons]) hk
  intro e hm
  rw [h,Walk.edges_append]
  exact List.mem_append_left _ hm

theorem high_right {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    (h : p = l.append (r.cons he)) (hp : p.IsPath) (hk : k ≤ key s(u,v)) :
    high key k r < high key k p := by
  have hn := hp.isTrail.edges_nodup
  rw [h,Walk.edges_append,Walk.edges_cons] at hn
  refine high_lt_of_pivot (e := s(u,v)) ?_ (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    (by simp [h,Walk.edges_append,Walk.edges_cons]) hk
  intro e hm
  rw [h,Walk.edges_append,Walk.edges_cons]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)

end

private def FirstFrom (key : Sym2 V → ℕ) (k : ℕ) (p : T.Walk a b)
    (fallback out : Option (V × V)) : Prop :=
  ∃ hit, First key k p hit ∧ out = hit.or fallback

private theorem firstFrom_append {l : T.Walk a u} {r : T.Walk v b} {he : T.Adj u v}
    {fallback out : Option (V × V)} (h : p = l.append (r.cons he))
    (hk : k ≤ key s(u,v)) (hf : FirstFrom key k l (some (u,v)) out) :
    FirstFrom key k p fallback out := by
  obtain ⟨hit,hfirst,rfl⟩ := hf
  cases hit with
  | none => exact ⟨some (u,v),⟨l,he,r,h,hk,hfirst⟩,rfl⟩
  | some e =>
    obtain ⟨x,y⟩ := e
    obtain ⟨l',he',r',h',hk',hl'⟩ := hfirst
    exact ⟨some (x,y),⟨l',he',r'.append (r.cons he),
      by rw [h,h',← Walk.append_assoc,Walk.cons_append],hk',hl'⟩,rfl⟩

variable [DecidableEq V]

private theorem find_go_meets {step : V → V → Paid (V × V)} {fuel : ℕ} {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hp : p.IsPath) (hf : high key k p ≤ fuel)
    (hs : ∀ ⦃u v⦄ (w : T.Walk u v), w.IsSubwalk p → u ≠ v →
      Meets (step u v) (fun e => Split key w e.1 e.2) A δ)
    (fallback : Option (V × V)) :
    Meets (find.go key k step fuel a b fallback) (FirstFrom key k p fallback)
      (fuel*A) (fuel*δ) := by
  induction fuel generalizing a b fallback with
  | zero =>
    rw [find.go]
    exact ret_meets ⟨none,no_high (Nat.eq_zero_of_le_zero hf),rfl⟩
      (by simp) (by simp)
  | succ n ih =>
    rw [find.go]
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl]
      have hnil := Walk.eq_nil_iff_nil.mpr (hp.nil_iff_eq.mpr rfl)
      exact ret_meets ⟨none,by simp [hnil,First],rfl⟩ (by positivity) (by positivity)
    · rw [ite_eq_right hab,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm (n*A) A,
        add_comm (n*δ) δ]
      refine (hs p ⟨.nil,.nil,by simp⟩ hab).seq (by positivity) ?_
      rintro ⟨u,v⟩ hsplit
      by_cases hk : key s(u,v) < k
      · rw [ite_eq_left hk]
        refine ret_meets ⟨none,?_,rfl⟩ (by positivity) (by positivity)
        exact fun e hm => (hsplit.top.2 e hm).trans_lt hk
      · rw [ite_eq_right hk]
        obtain ⟨l,he,r,h,_,_⟩ := hsplit
        have hk' := Nat.le_of_not_gt hk
        have hsub : l.IsSubwalk p := ⟨.nil,r.cons he,by simpa using h⟩
        have hhigh := high_left h hp hk'
        exact (ih (Walk.isPath_of_isSubwalk hsub hp) (by omega)
          (fun _ _ w hw => hs w (hw.trans hsub)) (some (u,v))).weaken
          (fun _ => firstFrom_append h hk') le_rfl le_rfl

theorem find_meets {step : V → V → Paid (V × V)} {fuel : ℕ} {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hp : p.IsPath) (hf : high key k p ≤ fuel)
    (hs : ∀ ⦃u v⦄ (w : T.Walk u v), w.IsSubwalk p → u ≠ v →
      Meets (step u v) (fun e => Split key w e.1 e.2) A δ) :
    Meets (find key k step fuel a b) (First key k p) (fuel*A) (fuel*δ) := by
  refine (find_go_meets hA hδ hp hf hs none).weaken ?_ le_rfl le_rfl
  rintro out ⟨hit,hh,rfl⟩
  cases hit <;> exact hh

theorem find_runs {step : V → V → Paid (V × V)} {Q : Pricing} {C : ℕ}
    (hs : ∀ a b, Builds Q (step a b)) (hc : ∀ a b, Bound (step a b) C)
    (fuel : ℕ) (a b : V) :
    Builds Q (find key k step fuel a b) ∧ Bound (find key k step fuel a b) (fuel*C) := by
  have go (fallback : Option (V × V)) (fuel : ℕ) (a b : V) :
      Builds Q (find.go key k step fuel a b fallback) ∧
        Bound (find.go key k step fuel a b fallback) (fuel*C) := by
    induction fuel generalizing a b fallback with
    | zero =>
      rw [find.go]
      exact ⟨Builds.ret _ _,ret_bound _ _⟩
    | succ n ih =>
      rw [find.go]
      split
      · exact ⟨Builds.ret _ _,ret_bound _ _⟩
      · have branches (e : V × V) :
            Builds Q (if key s(e.1,e.2) < k then ret fallback
              else find.go key k step n a e.1 (some e)) ∧
            Bound (if key s(e.1,e.2) < k then ret fallback
              else find.go key k step n a e.1 (some e)) (n*C) := by
          split
          · exact ⟨Builds.ret _ _,ret_bound _ _⟩
          · exact ih _ _ _
        rw [Nat.succ_mul,Nat.add_comm (n*C)]
        exact ⟨(hs a b).seq fun e => (branches e).1,(hc a b).seq fun e => (branches e).2⟩
  exact go none fuel a b

end PathPrinting.Blocks.Inspection
