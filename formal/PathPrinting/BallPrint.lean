module

public import PathPrinting.BallTable

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Locality SimpleGraph Paid

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {s t x y z : V}
  {p : G.Walk s t} {b A R n m : ℕ} {η δ : ℝ} {I : Span p.length}
  {ask : Node V} {f : Span p.length → ℝ}

/-- Output denotation. Each call computes a fresh singleton grid and
uses only its top hint. Neither continuation consults the earlier output. -/
def emit (ask : Node V) (m : ℕ) : ℕ → V → V → Paid (List V)
  | 0, _, _ => ret []
  | n+1, x, y => (build ask m {x} {y}).seq fun g =>
      match (getCell g x y).2 with
      | .inl r => ret r
      | .inr z =>
        (emit ask m n x z).seq fun l =>
          (emit ask m n z y).send fun r => l ++ r

omit [LinearOrder V] in
theorem Route.join {l r : List V} (hl : Route G x z l) (hr : Route G z y r)
    (he : G.dist x y = G.dist x z + G.dist z y) : Route G x y (l ++ r) := by
  obtain ⟨a,ha,rfl⟩ := hl
  obtain ⟨b,hb,rfl⟩ := hr
  exact ⟨a.append b,by rw [Walk.length_append,ha,hb,he],(Walk.tail_support_append _ _).symm⟩

def printRisk {d : ℕ} (I : Span d) (n : ℕ) (δ : ℝ) := (n:ℝ)*(2*I.len*δ)

theorem printRisk_nonneg {d : ℕ} (I : Span d) (n : ℕ) (h : 0 ≤ δ) :
    0 ≤ printRisk I n δ := by unfold printRisk; positivity

theorem Reliable.emit (h : Reliable ask p b A R η f δ)
    (hx : near G (p.getVert I.left) (boundaryRadius b) x)
    (hy : near G (p.getVert I.right) (boundaryRadius b) y)
    (hm : ∀ J : Span p.length, Enough η J m) (hf : Enough η I n) :
    Ensures (Balls.emit ask m n x y) (fun r t => Route G x y r ∧ Layers f I (n*m) t)
      (printRisk I n δ) := by
  induction n generalizing I x y with
  | zero => exact (hf.ne_zero rfl).elim
  | succ n ih =>
    have ht := h.table (I := I) (singleton h.positive hx) (singleton h.positive hy) (hm I)
    have hr : tableRisk I δ + printRisk I n δ ≤ printRisk I (n+1) δ := by
      unfold tableRisk printRisk
      push_cast
      linarith [h.risk]
    rw [Balls.emit]
    refine Ensures.weaken ?_ (fun _ _ h => h) hr
    apply ht.seq (printRisk_nonneg I n h.risk)
    rintro g t ⟨hg,ht⟩
    have hint := hg.hint x (Finset.mem_singleton_self x) y (Finset.mem_singleton_self y)
    cases he : (getCell g x y).2 with
    | inl r =>
      rw [he] at hint
      apply ensures_ret _ (printRisk_nonneg I n h.risk)
      refine ⟨hint,?_⟩
      rw [Nat.succ_mul,Nat.add_comm]
      exact ht.stack (Layers.zero f I _)
    | inr z =>
      rw [he] at hint
      obtain ⟨hd,k,hs,hz⟩ := hint
      obtain ⟨hfl,hfr⟩ := hs.children h.shrink hf
      have hsum : (hs.first.len:ℝ)+hs.last.len = I.len := by exact_mod_cast hs.sum
      have hsplit : printRisk I n δ = printRisk hs.first n δ + printRisk hs.last n δ := by
        unfold printRisk
        rw [← hsum]
        ring
      rw [hsplit]
      apply (ih (I := hs.first) hx hz hfl).seq (printRisk_nonneg _ n h.risk)
      rintro l u ⟨hl,hu⟩
      apply (ih (I := hs.last) hz hy hfr).send
      rintro r v ⟨hr,hv⟩
      refine ⟨hl.join hr hd,?_⟩
      rw [Nat.succ_mul,Nat.add_comm]
      exact ht.stack (hu.siblings hv rfl rfl rfl)

def printPath (ask : Node V) (m : ℕ) (s t : V) : Paid (List V) :=
  (emit ask m m s t).send (List.cons s)

def Shortest (G : SimpleGraph V) (s t : V) (out : List V) :=
  ∃ w : G.Walk s t, w.length = G.dist s t ∧ out = w.support ∧ out.Nodup

omit [LinearOrder V] in
theorem Route.print {r : List V} (h : Route G s t r) : Shortest G s t (s::r) := by
  obtain ⟨w,hw,rfl⟩ := h
  have ho : s::w.support.tail = w.support := by cases w <;> simp
  exact ⟨w,hw,ho,ho.symm ▸ (Walk.isPath_def w).mp (w.isPath_of_length_eq_dist hw)⟩

/-- With a local kernel correct on each legal request, both adaptive
recursions have a common public depth. Every pair of depths costs at
most one disjoint level. This bounds the sum of the kernel invoices. -/
theorem Reliable.print (h : Reliable ask p b A R η f δ)
    (hη : 0 < η) (hl : 0 < p.length) {N : ℕ} (hN : p.length ≤ N)
    {C : ℝ} (hc : ∀ S, Separate S → ∑ I ∈ S, f I ≤ C) :
    let m := depth η N
    Meets (printPath ask m s t) (Shortest G s t) ((m:ℝ)^2*C) (m*(2*p.length*δ)) := by
  intro m
  let I : Span p.length := ⟨0,p.length,hl,le_rfl⟩
  have hm (J : Span p.length) : Enough η J m := depth_enough hη h.shrink hN
  have hx : near G (p.getVert I.left) (boundaryRadius b) s := by
    simp [I,near]
  have hy : near G (p.getVert I.right) (boundaryRadius b) t := by
    simp [I,near]
  have he := h.emit (I := I) hx hy hm (hm I)
  have ht : printRisk I m δ = (m:ℝ)*(2*p.length*δ) := by simp [printRisk,I,Span.len]
  rw [ht] at he
  change Ensures ((Balls.emit ask m m s t).send (List.cons s))
    (fun r t => Shortest G s _ r ∧ t ≤ (m:ℝ)^2*C) _
  apply he.send
  rintro r t ⟨hr,hc'⟩
  exact ⟨hr.print,by simpa only [Nat.cast_mul,sq] using hc'.cap hc⟩

end PathPrinting.Balls
