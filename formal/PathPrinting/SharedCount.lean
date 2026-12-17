module

public import PathPrinting.SharedPool
public import PathPrinting.MeasuredCount

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open scoped Classical
open Recipe

theorem count_shared {V : Type} [Fintype V] {P : Pricing} {B N : ℕ}
    {ask : V → V → Paid (Option (V × V))}
    (h : ∀ x y, Shared P (ask x y) B N) (y : V) (n : ℕ) (x : V) :
    Shared P (countCall ask y n x) B (1 + n*(Fintype.card V*N*B+1)) := by
  obtain ⟨t,W,hl,hc,hw⟩ := Shared.family (g := fun x => ask x y) (fun x => h x y)
  have main : ∀ n, ∃ (r : V → Recipe P (ℕ × ℕ))
      (U : Finset (Recipe P (Option (ℕ × ℕ)))),
      (∀ x, (r x).law = countCall ask y n x) ∧
      U.card ≤ 1 + n*(Fintype.card V*N*B+1) ∧
      ∀ x m, m < B → ((r x).trim m).Covered U := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun _ => .stop (0,0), {.stop (some (0,0))}, ?_, by simp, ?_⟩
        · intro x
          rfl
        · intro x m hm
          simp [Recipe.trim, Recipe.Covered]
    | succ n ih =>
        obtain ⟨r,U,hr,hu,hU⟩ := ih
        let inc : ℕ × ℕ → ℕ × ℕ := fun a => (a.1+1,a.2+1)
        let f : Option (V × V) → Recipe P (ℕ × ℕ)
          | none => .stop (0,1)
          | some (_,v) => (r v).rename inc
        let U' := insert (Recipe.stop (some (0,1))) (U.image (Recipe.rename (Option.map inc)))
        refine ⟨fun x => (t x).follow f, splicePool W f B ∪ U', ?_, ?_, ?_⟩
        · intro x
          rw [law_follow, hl]
          simp only [countCall]
          congr 1
          funext a
          cases a with
          | none => rfl
          | some e =>
              rcases e with ⟨u,v⟩
              simp [f, rename_law, hr, inc]
        · have hs := splicePool_card W f B
          have hi : U'.card ≤ 1 + U.card := by
            calc
              U'.card ≤ (U.image (Recipe.rename (Option.map inc))).card + 1 :=
                Finset.card_insert_le _ _
              _ ≤ U.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
              _ = 1 + U.card := Nat.add_comm _ _
          have hb : (splicePool W f B ∪ U').card ≤ W.card * B + (1 + U.card) :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add hs hi)
          have hw' : W.card * B ≤ Fintype.card V * N * B :=
            Nat.mul_le_mul_right B hc
          rw [Nat.succ_mul]
          omega
        · intro x m hm
          apply (hw x m hm).splice hm
          intro a ha b hb
          cases a with
          | none =>
              simp [f, Recipe.trim, Recipe.Covered, U']
          | some e =>
              rcases e with ⟨u,v⟩
              change (((r v).rename inc).trim b).Covered U'
              rw [rename_trim]
              exact ((hU v b hb).rename _).mono (by
                intro z hz
                exact Finset.mem_insert_of_mem hz)
  obtain ⟨r,U,hr,hc,hw⟩ := main n
  exact ⟨r x,U,hr x,hc,hw x⟩

end PathPrinting.Forest
