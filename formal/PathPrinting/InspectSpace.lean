module

public import PathPrinting.InspectStack

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection.Gauge
open Paid PathPrinting.Blocks.Inspection.Task

variable {V : Type} {B n : ℕ}

/-- Every pending piece fits the level and fuel bounds, and its suffix
leaves room for two additional entries per remaining level. -/
def StackPieces (B n : ℕ) : List (Task V) → Prop
  | [] => True
  | write _ :: s => StackPieces B n s
  | piece m f _ _ :: s => m ≤ n ∧ f ≤ B ∧ s.length + 2*m ≤ 2*n ∧ StackPieces B n s

def Small (B n : ℕ) (s : List (Task V)) : Prop :=
  s.length ≤ 2*n+1 ∧ StackPieces B n s

theorem Small.nil : Small B n ([] : List (Task V)) :=
  ⟨Nat.zero_le _, trivial⟩

theorem Small.tail {t : Task V} {s : List (Task V)} (h : Small B n (t :: s)) :
    Small B n s := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_⟩
  cases t with
  | write _ => exact h.2
  | piece _ _ _ _ => exact h.2.2.2.2

private theorem small_ret {v w : Option V} {s s' : List (Task V)} {c : ℕ}
    (hs : Small B n s) (h : ((.inr (v,s') : Tick V _),c) ∈ (ret (.inr (w,s))).support) :
    Small B n s' := by
  have he := (PMF.mem_support_pure_iff _ _).mp h
  have hr : s' = s := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
  rwa [hr]

section
variable (g : Gauge V)

theorem small_beginAt (n : ℕ) (a b : V) :
    Small g.budget n [g.beginAt n a b] := by
  simp [Small, StackPieces, beginAt]

private theorem small_descend {j f : ℕ} {a b u v : V} {s : List (Task V)}
    (hs : Small g.budget n (piece (j+1) f a b :: s)) :
    Small g.budget n (g.beginAt j u v :: s) := by
  obtain ⟨hl, hm, _, hp, htail⟩ := hs
  exact ⟨hl, by omega, le_rfl, by omega, htail⟩

private theorem small_resume {j f : ℕ} {a b : V} {s : List (Task V)}
    (hs : Small g.budget n (piece (j+1) (f+1) a b :: s)) (e : Option (V × V)) :
    Small g.budget n (g.resume j f a b s e) := by
  rcases e with _ | ⟨u,v⟩
  · exact g.small_descend hs
  · obtain ⟨_, hm, hf, hp, htail⟩ := hs
    change (s.length+3 ≤ 2*n+1) ∧ j ≤ n ∧ g.budget ≤ g.budget ∧
      s.length+2+2*j ≤ 2*n ∧ j+1 ≤ n ∧ f ≤ g.budget ∧
      s.length+2*(j+1) ≤ 2*n ∧ StackPieces g.budget n s
    exact ⟨by omega, by omega, le_rfl, by omega, hm, by omega, hp, htail⟩

/-- The saved stack remains small on every supported continuation, even on
incorrect search outcomes. -/
theorem small_replay [DecidableEq V] {s s' : List (Task V)} {v : Option V} {c : ℕ}
    (hs : Small g.budget n s) (h : (.inr (v,s'),c) ∈ (g.replay s).support) :
    Small g.budget n s' := by
  unfold replay at h
  split at h
  · simp [Paid.ret] at h
  · exact small_ret hs.tail h
  · exact small_ret hs.tail h
  · exact small_ret (g.small_descend hs) h
  · unfold Paid.send at h
    obtain ⟨⟨e,_⟩,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    have hr : _ = s' := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
    rw [← hr]
    exact g.small_resume hs e

end

abbrev StackEntry (V : Type) (B n : ℕ) := V ⊕ Fin (n+1) × Fin (B+1) × V × V

def encodeTask (B n : ℕ) : Task V → StackEntry V B n
  | write v => .inl v
  | piece m f a b =>
      .inr (⟨min m n, Nat.lt_succ_of_le (min_le_right _ _)⟩,
        ⟨min f B, Nat.lt_succ_of_le (min_le_right _ _)⟩,a,b)

def decodeTask : StackEntry V B n → Task V
  | .inl v => write v
  | .inr (m,f,a,b) => piece m.val f.val a b

def encodeStack (s : {s : List (Task V) // Small B n s}) :
    Fin (2*n+1) → Option (StackEntry V B n) :=
  fun i => (s.val[i.val]?).map (encodeTask B n)

def decodeStack (r : Fin (2*n+1) → Option (StackEntry V B n)) :
    {s : List (Task V) // Small B n s} := by
  classical
  let s := (List.ofFn r).filterMap (fun x => x.map decodeTask)
  exact if h : Small B n s then ⟨s,h⟩ else ⟨[], Small.nil⟩

private theorem map_decodeTask (s : List (Task V)) (hs : StackPieces B n s) :
    ∀ t ∈ s, decodeTask (encodeTask B n t) = t := by
  induction s with
  | nil => simp
  | cons t s ih =>
    cases t with
    | write v =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact ih hs t ht
    | piece m f a b =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [encodeTask, decodeTask, min_eq_left hs.1, min_eq_left hs.2.1]
      · exact ih hs.2.2.2 t ht

private theorem decodeStack_row {K : ℕ} (s : List (Task V)) (hl : s.length ≤ K)
    (hs : ∀ t ∈ s, decodeTask (encodeTask B n t) = t) :
    (List.ofFn (fun i : Fin K => (s[i.val]?).map (encodeTask B n))).filterMap
      (fun x => x.map decodeTask) = s := by
  induction K generalizing s with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    simp [he]
  | succ K ih =>
    cases s with
    | nil => simp
    | cons t s =>
      have hlen : s.length ≤ K := Nat.le_of_succ_le_succ hl
      have hhead := hs t (by simp)
      have htail : ∀ t ∈ s, decodeTask (encodeTask B n t) = t :=
        fun t ht => hs t (List.mem_cons_of_mem _ ht)
      simpa [List.ofFn_succ, hhead] using congrArg (List.cons t) (ih s hlen htail)

theorem decodeStack_encodeStack :
    Function.LeftInverse (decodeStack (V := V) (B := B) (n := n)) encodeStack := by
  intro ⟨s,hs⟩
  have hr : (List.ofFn (encodeStack ⟨s,hs⟩)).filterMap (fun x => x.map decodeTask) = s :=
    decodeStack_row s hs.1 (map_decodeTask s hs.2)
  apply Subtype.ext
  unfold decodeStack
  dsimp only
  rw [hr, dite_eq_left hs]

theorem encodeStack_injective :
    Function.Injective (encodeStack (V := V) (B := B) (n := n)) :=
  decodeStack_encodeStack.injective

theorem small_card [Finite V] :
    Nat.card {s : List (Task V) // Small B n s} ≤
      (Nat.card V + (n+1)*((B+1)*(Nat.card V * Nat.card V)) + 1)^(2*n+1) := by
  have h := Nat.card_le_card_of_injective _ (encodeStack_injective (V := V) (B := B) (n := n))
  have ho : Nat.card (Option (StackEntry V B n)) = Nat.card (StackEntry V B n) + 1 := by
    rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum,
      Nat.card_unique (α := PUnit)]
  simpa only [Nat.card_fun, Nat.card_fin, ho, StackEntry, Nat.card_sum, Nat.card_prod] using h

end PathPrinting.Blocks.Inspection.Gauge
