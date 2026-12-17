module

public import PathPrinting.ScanBits
public import PathPrinting.WalkPulse

@[expose] public section
noncomputable section
open scoped Classical

namespace PathPrinting.Recipe

theorem tally_stores {P : Pricing} {p : PMF Bool} {w : ℕ}
    (ok : P Bool p w) (n : ℕ) :
    (tally ok n (fun x => .stop x) n 0 (by simp)).Stores ((n+1)^2) := by
  let f : Fin (n+1) × Fin (n+1) → Recipe P ℝ := fun z =>
    if h : z.2.val + z.1.val ≤ n then
      tally ok n (fun x => .stop x) z.1.val z.2 h
    else .stop 0
  let W := Finset.univ.image f
  have root (k : ℕ) (a : Fin (n+1)) (h : a.val+k ≤ n) :
      tally ok n (fun x => .stop x) k a h ∈ W := by
    apply Finset.mem_image.mpr
    refine ⟨(⟨k, by omega⟩,a), Finset.mem_univ _, ?_⟩
    simp [f, h]
  have cover (k : ℕ) : ∀ (a : Fin (n+1)) (h : a.val+k ≤ n),
      (tally ok n (fun x => .stop x) k a h).Covered W := by
    induction k with
    | zero =>
      intro a h
      simpa [tally, Covered] using root 0 a h
    | succ k ih =>
      intro a h
      rw [tally, Covered]
      exact ⟨by simpa [tally] using root (k+1) a h,
        fun b _ => ih _ _⟩
  refine ⟨W, ?_, cover n 0 (by simp)⟩
  calc
    W.card ≤ (Finset.univ : Finset (Fin (n+1) × Fin (n+1))).card := Finset.card_image_le
    _ = (n+1)^2 := by simp [sq]

end PathPrinting.Recipe

namespace PathPrinting.Forest

open Schedule ProbabilityTheory MeasureTheory
open scoped GraphFlow

def packetSize (V : Type) [Fintype V] (w : ℕ) :=
  (w+1)^2 + (Fintype.card V)^2 + 2

def Packet (V : Type) [Fintype V] (S : Pricing) : Pricing :=
  fun X p w => ∃ t : Recipe S X, t.law = ticket p w ∧ t.Within w ∧
    t.Stores (packetSize V w)

set_option backward.isDefEq.respectTransparency false in
theorem Packet.row {V : Type} [Fintype V] {S : Pricing} (q : ℝ)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (n c : ℕ)
    (ok : S Bool (binaryPMF q hq) c) (hc : 0 < c) :
    Packet V S _ (meanLaw q hq n) (n*c) := by
  let t := Recipe.tally ok n (fun x => .stop x) n 0 (by simp)
  refine ⟨t, ?_, ?_, ?_⟩
  · dsimp [t]
    rw [Recipe.measure_row (binary q hq) ok n (fun x => .stop x)]
    rw [show (fun z : ℝ => (Recipe.stop z : Recipe S ℝ).law) = Paid.ret by rfl,
      Paid.seq_ret]
    rfl
  · exact Recipe.tally_within ok _ _ _ (le_refl _) (by intro x; simp [Recipe.Within])
  · apply (Recipe.tally_stores ok n).mono
    have hn : n ≤ n*c := by nlinarith
    unfold packetSize
    have hh : (n+1)^2 ≤ (n*c+1)^2 := Nat.pow_le_pow_left (by omega) _
    omega

theorem edge_card_le {V : Type} [Fintype V] (G : SimpleGraph V) :
    Fintype.card G.edgeSet ≤ (Fintype.card V)^2 := by
  obtain ⟨E,hE⟩ := GraphFlow.exists_orientation G
  have hinj : Function.Injective (fun e => (E.tail e,E.head e)) := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Subtype.ext (by rw [← hE x,← hE y,h₁,h₂])
  simpa [sq] using Fintype.card_le_of_injective _ hinj

theorem Packet.edge {V : Type} [Fintype V] {S : Pricing} {G : SimpleGraph V}
    (Q : Search G) (i : Q.Row)
    (ok : S _ (Q.pmf i) (steps (longClock i.1) 17)) :
    Packet V S _ (Q.pmf i) (steps (longClock i.1) 17) := by
  let t := Recipe.ask (Q.pmf i) (steps (longClock i.1) 17) ok (fun x => .stop x)
  let W := insert t (Finset.univ.image (fun x => Recipe.stop x))
  have he := edge_card_le G
  refine ⟨t, ?_, ?_, ⟨W, ?_, ?_⟩⟩
  · simp [t, Recipe.law, Paid.seq_ret]
  · simp [t, Recipe.Within]
  · have h := Finset.card_image_le (s := (Finset.univ : Finset (Option G.edgeSet)))
        (f := fun x => (Recipe.stop x : Recipe S (Option G.edgeSet)))
    have hi := Finset.card_insert_le t (Finset.univ.image (fun x => Recipe.stop x))
    simp only [Finset.card_univ, Fintype.card_option] at h
    change (insert t (Finset.univ.image (fun x => Recipe.stop x))).card ≤ _
    unfold packetSize
    omega
  · simp [t, W, Recipe.Covered]

theorem WalkDraw.packet {V X : Type} [Fintype V] {p : PMF X} {w : ℕ}
    (ok : WalkDraw V X p w) :
    ∃ t : Recipe (Pulse V) X, t.law = ticket p w ∧ t.Within w ∧
      t.Stores (packetSize V w) := by
  cases ok with
  | probe H s t c h J n j =>
    exact Packet.row _ _ n _ (.probe H s t c h J j) (Pulse.positive (.probe H s t c h J j))
  | test Q i n =>
    exact Packet.row _ _ n _ (.test Q i) (Pulse.positive (.test Q i))
  | label Q T i n =>
    rw [Q.slotPrice_mul]
    exact Packet.row _ _ n _ (.label Q T i) (Pulse.positive (.label Q T i))
  | edge Q i => exact Packet.edge Q i (.edge Q i)

end PathPrinting.Forest
