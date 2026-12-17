module

public import PathPrinting.PrintCall

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph GraphFlow Paid

variable {V I : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
  {p : G.Walk s t} {w : D.Walk x y} {c : V → ℕ} {β μ a M δ T : ℝ} {C : Scheme}
  {read : Fetch V I} {k : ℕ} {slots : List I} {F : Script.Maker V I}

def CompleteAt (C : Scheme) (G : SimpleGraph V) (s t : V) (c : V → ℕ)
    (μ a : ℝ) (k : ℕ) (F : Script.Maker V I) (risk : SimpleGraph V → V → V → ℝ) :=
  ∀ {D : SimpleGraph V} {x y : V} {w : D.Walk x y} {read : Fetch V I},
    TrueCall G s t w μ → Represents D read → Enough C.R w.length (C.mark D x y) k →
    Ensures (F D read x y).eval (C.Output G c a D read x y w.length) (risk D x y)

def Complete (C : Scheme) (G : SimpleGraph V) (s t : V) (c : V → ℕ)
    (μ a δ : ℝ) (k : ℕ) (F : Script.Maker V I) :=
  C.CompleteAt G s t c μ a k F (fun _ _ _ => C.A.treeRisk δ k)

variable [DecidableEq V]
namespace Sound
variable (h : C.Sound p c β μ a M δ)
include h

theorem descend_at {risk : SimpleGraph V → V → V → ℝ}
    (hw : TrueCall G s t w μ) (hr : Represents D read)
    (hl : 0 < w.length) (hk : Enough C.R w.length (C.mark D x y) (k+1))
    (ih : C.CompleteAt G s t c μ a k F risk) {b : Arrow V I}
    (hb : read b.src b.slot = some b.dst) (hs : Split D x y C.R (b.src,b.dst))
    (ht : T + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y)
    (hn : ∀ {D' : SimpleGraph V} {u v : V} {q : D'.Walk u v},
      TrueCall G s t q μ → 0 ≤ risk D' u v) :
    Ensures (descend F D read x y (some b)).eval
      (fun z t => C.Output G c a D read x y w.length z (T+t))
      (risk (D.deleteEdges {s(b.src,b.dst)}) x b.src +
       risk (D.deleteEdges {s(b.src,b.dst)}) b.dst y) := by
  obtain ⟨o,ho,hwo⟩ := hw.ambient
  obtain ⟨adj,l,r,o',hlw,hrw,he,hl',hr',ho',hli,hri⟩ :=
    hs.children hw.witness h.density h.unit hw.sub ho hwo
  have hlc : TrueCall G s t l μ := ⟨(D.deleteEdges_le _).trans hw.sub,hlw,o',ho',hli⟩
  have hrc : TrueCall G s t r μ := ⟨(D.deleteEdges_le _).trans hw.sub,hrw,o',ho',hri⟩
  have hread : Represents (D.deleteEdges {s(b.src,b.dst)}) (Runner.remove read s(b.src,b.dst)) :=
    hr.delete _
  have hleft := ih hlc hread (hk.child h.balance.1 h.balance.2 hl' _)
  have hright := ih hrc hread (hk.child h.balance.1 h.balance.2 hr' _)
  rw [descend,Script.eval_join]
  apply hleft.seq (hn hrc)
  rintro a₁ t₁ ⟨hd₁,hi₁⟩
  rw [ite_eq_left hd₁.1]
  apply hright.send
  rintro a₂ t₂ ⟨hd₂,hi₂⟩
  refine ⟨Delivered.join adj hb he hd₁ hd₂,Invoice.join hs (hw.witness.1 ▸ hl) hi₁ hi₂ ?_⟩
  rw [← he]
  push_cast
  linarith only [ht]

theorem descend_ok (hw : TrueCall G s t w μ) (hr : Represents D read)
    (hl : 0 < w.length) (hk : Enough C.R w.length (C.mark D x y) (k+1))
    (ih : C.Complete G s t c μ a δ k F) {b : Arrow V I}
    (hb : read b.src b.slot = some b.dst) (hs : Split D x y C.R (b.src,b.dst))
    (ht : T + (1+(C.fee:ℝ)) ≤ C.charge G c a D x y) :
    Ensures (descend F D read x y (some b)).eval
      (fun z t => C.Output G c a D read x y w.length z (T+t))
      (C.A.treeRisk δ k + C.A.treeRisk δ k) :=
  h.descend_at hw hr hl hk ih hb hs ht (fun _ => (C.A.treeRisk_pos h.risk k).le)

/-- Induct on the shared active-frame guard. The two ordinary children
contract; any required dry child has the same length but cannot issue
another backup before a contraction. Costs and correctness refer to
one joint event, including validation of all needed comparisons. -/
theorem recursive (hi : ∀ i, i ∈ slots) (k : ℕ) :
    C.Complete G s t c μ a δ k (C.build G c slots k) := by
  induction k with
  | zero =>
    intro D x y w read hw _ hk
    have he : x = y := Walk.eq_of_length_eq_zero hk.zero
    subst y
    rw [build_self,Script.eval,hk.zero]
    apply ensures_ret _ (C.A.treeRisk_pos h.risk _).le
    exact ⟨⟨rfl,.nil,rfl,.nil _⟩,by simpa using Invoice.zero C G D c a x x⟩
  | succ k ih =>
    intro D x y w read hw hr hk
    by_cases hxy : x = y
    · subst y
      have he : w.length = 0 := hw.witness.1.trans D.dist_self
      rw [build_self,Script.eval,he]
      apply ensures_ret _ (C.A.treeRisk_pos h.risk _).le
      exact ⟨⟨rfl,.nil,rfl,.nil _⟩,by simpa using Invoice.zero C G D c a x x⟩
    have hl : 0 < w.length := by
      rw [hw.witness.1]
      exact Nat.pos_of_ne_zero (dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy,w.reachable⟩)
    obtain ⟨he,hδ,ht⟩ := C.A.treeRisk_split h.risk k
    have hback := h.backed hw hl hr hk (C.build_fits G c slots k) ih
    rw [← hδ] at hback
    have hchoose := h.choose_ok hw he hback hl hr hi
    simp only [build,ite_eq_right hxy,Script.eval]
    refine Ensures.weaken ?_ (fun _ _ h' => h') ht
    have hnon := (C.A.treeRisk_pos h.risk k).le
    apply hchoose.seq (add_nonneg hnon hnon)
    rintro z T ⟨⟨b,rfl,hb,hs⟩,hinv⟩
    exact h.descend_ok hw hr hl hk ih hb hs hinv

end Sound
end PathPrinting.Electrical.Scheme
