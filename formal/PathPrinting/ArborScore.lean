module

public import PathPrinting.ArborStage
public import PathPrinting.ArborNumerals

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Hash

def Search.forwardShape {V : Type} {F : SimpleGraph V} (Q : Search F) {r L : ℕ}
    (f : V ↪ Bits r) (x y : V) (τ : Fin L → Seed r) (j : Fin (r+1)) :
    ∀ z, Q.TaskShape f (Q.forwardTask f x y τ j z)
  | (i,.inl _) => .forward x y (τ i) j
  | (i,.inr (.inl k)) => .lookup (τ i) j k.val
  | (i,.inr (.inr (k,v))) => .exceptRank (τ i) j k v

namespace Arbor
open Search
variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V)
  (c : V → ℕ) (u : Site V a)

abbrev tape := (gauge b c u.T u.z).τ

def lookupWith (k : Label V a) (n : ℕ) : Micro b c a (Option ℕ) :=
  let Q := base b c u
  readPlan b c u (fun i => focus b c u (Q.lookupShape b.f (tape b c u) k i))
    (Q.lookupScan _ n)

def lookupOp (k : Label V a) : Micro b c a (Option ℕ) :=
  lookupWith b c u k (labelCount 1 (base b c u).K (names V) ((Fintype.card V)^(a+128)))

def tagWith (x y : V) (U B n : ℕ) : Micro b c a (Option (Label V a)) :=
  let Q := base b c u
  let j := widthExp (names V) (64*U)
  readPlan b c u (fun i => focus b c u (Q.forwardShape b.f x y (tape b c u) j i))
    (Q.codeScan U B n j (tags V a))

def tagOp (x y : V) (U B : ℕ) : Micro b c a (Option (Label V a)) :=
  tagWith b c u x y U B (tagCount (tags V a) (base b c u).K (names V) ((Fintype.card V)^(a+128)))

theorem lookupOp_eq (k : Label V a) :
    (lookupOp b c u k).serve (pay G) = respond b G c (.read u k) := by
  let Q := small b G c u none
  let τ := tape b c u
  let δ := (gauge b c u.T u.z).δ
  have hn := label_count (base b c u) Unit (names V) (Fintype.card V) (a+128)
  rw [Fintype.card_unit] at hn
  simp only [lookupOp,hn]
  refine Eq.trans ?_ (Q.plain_read δ b.f τ k)
  apply readPlan_eq
  intro i j
  exact ⟨rfl,rfl,focus_goal b c u ((base b c u).lookupShape b.f τ k i) j⟩

theorem tagOp_eq (x y : V) (U B : ℕ) :
    (tagOp b c u x y U B).serve (pay G) = respond b G c (.tag u x y U B) := by
  let Q := small b G c u none
  let τ := tape b c u
  let δ := (gauge b c u.T u.z).δ
  let j := widthExp (names V) (64*U)
  simp only [tagOp,tag_count (base b c u)]
  refine Eq.trans ?_ (Q.plain_forward δ b.f τ x y U B)
  apply readPlan_eq
  intro i d
  have hg := focus_goal b c u ((base b c u).forwardShape b.f x y τ j i) d
  rcases i with ⟨i,_ | _ | ⟨k,v⟩⟩ <;> exact ⟨rfl,rfl,hg⟩

end Arbor
end PathPrinting.Forest
