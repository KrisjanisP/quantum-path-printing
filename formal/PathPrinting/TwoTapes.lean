module

public import PathPrinting.Contexts
public import PathPrinting.Hierarchy
public import PathPrinting.ChanceProd

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Hash SeedWalk
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

def vertexLabels (V : Type) [Fintype V] : V ↪ Bits (Direction.width (Fintype.card V)) :=
  (vertexNumber V).trans (padNumber _ (by unfold Direction.width; omega))

theorem vertexLabels_rank (x : V) :
    (ranks _ (vertexLabels V x)).val = (vertexNumber V x).val :=
  padNumber_rank (Direction.width (Fintype.card V)) (by unfold Direction.width; omega)
    (vertexNumber V x)

abbrev CutPlan.CutTape (Q : CutPlan G) :=
  Coins (halfSeed (Fintype.card V)) (spacing Q.N) Q.L

abbrev DirectionTape (n a : ℕ) := Coins (Direction.side n) 1 (trials (Direction.confidence n a))

/-- Two independent uniform words. The first determines all reachable
components, including the true route intervals used by the disabling rule.
The second word covers every choice of checkpoint and exit in these graphs. -/
theorem two_for (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hl : p.length ≤ T) (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T a
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n a
    Q.Valid ∧ Q.h Q.m = 1 ∧
      (∃ b ≤ (46 + 4800000*(10+2*(a+7)) + 16000000*(a+8))*Nat.clog 2 n,
        Fintype.card Ω = 2^b) ∧
      ∀ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
        (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
        let S := {ω : Ω | Q.rootOK (seeds e ω.1)}
        15/16 ≤ chance S ∧
          chance {ω : Ω | ω ∈ S ∧
            (¬ Q.Safe (seeds e ω.1) ∨ ¬ Q.Tagged (seeds e ω.1) f c (seeds g ω.2))} /
              chance S ≤ 2/(n:ℝ)^a := by
  intro n Q u w r Ω
  have hsize : 17 ≤ Nat.clog 2 n := by unfold n; omega
  obtain ⟨hQ,hend,_,⟨b,hb,hcard⟩,hall⟩ := hierarchy_for hG p hp T a hl hu hn
  obtain ⟨d,hd,hsize'⟩ := Direction.tape_size n a hsize
  refine ⟨hQ,hend,⟨b+d,?_,?_⟩,?_⟩
  · change b ≤ (12 + 4800000*(10+2*(a+7))) * Nat.clog 2 n at hb
    nlinarith
  · rw [Fintype.card_prod,hcard,hsize',pow_add]
  intro e g
  obtain ⟨hs,he⟩ := hall e
  have hN : Q.N ≤ n := (baseLog_spec n (by omega)).2.2
  let F (w : Q.CutTape) := {w' : DirectionTape n a | ¬ Q.Tagged (seeds e w) f c (seeds g w')}
  have hf : ∀ w, chance (F w) ≤ 1/(n:ℝ)^a := fun w =>
    Q.tag_failure (seeds e w) c hQ hN f hc hw hsize a g
  obtain ⟨hs',he'⟩ := chance_pair _ _ F _ _ (by linarith : 0 < chance (Q.survive e (spacing Q.N)))
    he hf
  have hden : 15/16 ≤ chance {ω : Q.CutTape × DirectionTape n a | Q.rootOK (seeds e ω.1)} :=
    hs'.symm ▸ hs
  refine ⟨hden,?_⟩
  rw [← hs'] at he'
  exact he'.trans (by change 1/(n:ℝ)^a + 1/(n:ℝ)^a ≤ 2/(n:ℝ)^a; rw [← add_div]; norm_num)


theorem two_tapes (hG : G.IsAcyclic) (p : G.Walk s t) (hp : p.IsPath) (T a : ℕ)
    (hl : p.length ≤ T) (hu : T ≤ 8*p.length) (hn : a+17 ≤ Nat.clog 2 (Fintype.card V))
    (c : V → ℕ) (hc : ∀ v, 1 ≤ c v) (hw : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    (f : V ↪ Bits (Direction.width (Fintype.card V))) :
    let n := Fintype.card V
    let Q := scheme p T a
    let u := halfSeed n
    let w := Direction.side n
    let r := Direction.width n
    let Ω := Q.CutTape × DirectionTape n a
    Q.Valid ∧ Q.h Q.m = 1 ∧
      (∃ b ≤ (46 + 4800000*(10+2*(a+7)) + 16000000*(a+8))*Nat.clog 2 n,
        Fintype.card Ω = 2^b) ∧
      ∃ (e : Torus u ≃ Seed Q.r × Bits (2*u-(3*Q.r-1)))
        (g : Torus w ≃ Seed r × Bits (2*w-(3*r-1))),
        let S := {ω : Ω | Q.rootOK (seeds e ω.1)}
        15/16 ≤ chance S ∧
          chance {ω : Ω | ω ∈ S ∧
            (¬ Q.Safe (seeds e ω.1) ∨ ¬ Q.Tagged (seeds e ω.1) f c (seeds g ω.2))} /
              chance S ≤ 2/(n:ℝ)^a := by
  intro n Q u w r Ω
  obtain ⟨hQ, _, _, _, e, _⟩ := hierarchy hG p hp T a hl hu hn
  have hr : 0 < Direction.width n := by unfold Direction.width n; omega
  have hpad : 3*Direction.width n-1 ≤ 2*Direction.side n := by
    unfold Direction.width Direction.side
    omega
  let g := pack hr hpad
  obtain ⟨hv, hm, hc', h⟩ := two_for hG p hp T a hl hu hn c hc hw f
  exact ⟨hv, hm, hc', e, g, h e g⟩

end PathPrinting.Forest
