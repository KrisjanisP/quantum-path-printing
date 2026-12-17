module

public import PathPrinting.ArborSocket

@[expose] public section
noncomputable section
open scoped Classical
namespace PathPrinting.Dialogue
variable {Ω Ψ A B : Type} {q : Menu Ω} {r : Menu Ψ}
  {F : ∀ i, Finset (q.Answer i)} {G : ∀ j, Finset (r.Answer j)}
  {N M K : ℕ}

theorem uses_true (t : Dialogue q A) : t.Uses (fun _ => True) := by
  induction t with
  | stop => trivial
  | ask _ _ ih => exact ⟨trivial,ih⟩

/-- Multiply only by the number of possible terminal states of the caller,
even for a reply type such as the naturals with no a priori finite alphabet. -/
theorem FitsSize.splice {t : Dialogue q A} {k : A → Dialogue q B} (h : FitsSize F t N)
    (hk : ∀ a, FitsSize F (k a) M) : FitsSize F (t.bind k) (N*(M+1)) := by
  have hn : N*(M+1) = N * Fintype.card Unit * (M+1) := by simp
  rw [hn]
  apply h.substitute (uses_true _) (fun d _ => d.bind k) _ ()
  intro d _ _
  cases d with
  | stop a =>
    obtain ⟨U,hU,hu⟩ := hk a
    exact ⟨U,hU.trans (Nat.le_succ _),fun _ _ => hu.mono Finset.subset_union_left⟩
  | ask i f =>
    refine ⟨{(Dialogue.ask i f).bind k},by simp,fun _ hw =>
      ⟨Finset.mem_union_left _ (Finset.mem_singleton_self _),?_⟩⟩
    exact fun x hx => (hw x hx ()).mono Finset.subset_union_right

/-- Slack is a single instruction reached only after the answer. -/
theorem FitsSize.expanded {t : Dialogue q A} (h : FitsSize F t N)
    (w : ℕ → r.Index) (read : ∀ i, Dialogue r (q.Answer i))
    (slack : ∀ i, q.Answer i → ℕ)
    (hr : ∀ i, Cover G (F i) (read i) M) (hc : ∀ i, (F i).card ≤ K) :
    FitsSize G (t.expand (fun n => .ask (w n) (fun _ => .stop ())) read slack)
      (N*(M+K+1)) := by
  let D := fun z : Dialogue q A =>
    z.expand (fun n => .ask (w n) (fun _ => .stop ())) read slack
  have hn : N*(M+K+1) = N * Fintype.card Unit * (M+K+1) := by simp
  rw [hn]
  apply h.substitute (uses_true _) (fun d _ => D d) _ ()
  intro d _ _
  cases d with
  | stop a => exact ⟨{.stop a},by simp,fun _ _ => Finset.mem_union_left _ (by simp)⟩
  | ask i k =>
    let tail := fun x => Dialogue.ask (w (slack i x)) (fun _ => D (k x))
    obtain ⟨U,hU,hu⟩ := hr i tail
    let E := (F i).image tail
    have he : E.card ≤ K := Finset.card_image_le.trans (hc i)
    refine ⟨U ∪ E,(Finset.card_union_le _ _).trans (by omega),fun W hw => ?_⟩
    rw [Finset.union_assoc]
    apply hu
    intro x hx
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩),
      fun _ _ => (hw x hx ()).mono Finset.subset_union_right⟩

variable (charge : ℕ → Dialogue r Unit) (read : ∀ i, Dialogue r (q.Answer i))
  (price : A → ℕ)

/-- The accumulated scan debit is used only in a truncated subtraction.
All registers above the greatest possible invoice have identical futures. -/
theorem settle_saturates (hp : ∀ a, price a ≤ K) (t : Dialogue q A) (s : ℕ) :
    t.settle charge read price (min s K) = t.settle charge read price s := by
  induction t generalizing s with
  | stop a =>
    rw [settle,settle,show price a - min s K = price a - s by have := hp a; omega]
  | ask i k ih =>
    rw [settle,settle]
    congr 1
    funext x
    have he : min (min s K + q.price i) K = min (s + q.price i) K := by omega
    exact (ih x _).symm.trans ((congrArg ((k x).settle charge read price) he).trans (ih x _))

theorem FitsSize.settled {t : Dialogue q A} (h : FitsSize F t N)
    (w : ℕ → r.Index) (hr : ∀ i, Cover G (F i) (read i) M)
    (hp : ∀ a, price a ≤ K) :
    FitsSize G (t.settle (fun n => .ask (w n) (fun _ => .stop ())) read price 0)
      (N*(K+1)*(M+2)) := by
  let R : ℕ → Dialogue r Unit := fun n => .ask (w n) (fun _ => .stop ())
  let D := fun (d : Dialogue q A) (s : Fin (K+1)) => d.settle R read price s.val
  rw [← Fintype.card_fin (K+1)]
  apply h.substitute (uses_true _) D _ 0
  intro d _ s
  cases d with
  | stop a =>
    refine ⟨{D (.stop a) s,.stop a},?_,fun W _ => ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · exact ⟨Finset.mem_union_left _ (Finset.mem_insert_self _ _),
        fun _ _ => Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  | ask i k =>
    let v : Fin (K+1) := ⟨min (s.val+q.price i) K,Nat.lt_succ_of_le (min_le_right _ _)⟩
    obtain ⟨U,hU,hu⟩ := hr i (fun x => (k x).settle R read price (s.val+q.price i))
    refine ⟨U,hU.trans (by omega),fun W hw => hu W fun x hx => ?_⟩
    have he := hw x hx v
    exact (settle_saturates R read price hp (k x) (s.val+q.price i)) ▸
      (show FitsPool G W ((k x).settle R read price (min (s.val+q.price i) K)) from he)

end PathPrinting.Dialogue
