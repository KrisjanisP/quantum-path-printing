module

public import PathPrinting.BallFuelLaw
public import PathPrinting.BallRates

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Physical Paid Forest Slots

variable {V U : Type} [Fintype V] [LinearOrder V] {c : V → ℕ} {w : ℕ}
  {R : Routes V U c w} {O : U → Word w} {B : Bank V c}
  {P : Settings} {G : SimpleGraph V} {r b A k N : ℕ} {α a C M δ : ℝ}

namespace Body

/-- The hard limits apply even with the wrong distance cap and on
faulty histories. Only the joint success event needs `Q`. -/
structure Delivers (T : Body P G B R O r b A α) (s t : V) (K : ℕ) (M : ℝ)
    (cap : ℕ) (Q : Prop) (price δ : ℝ) : Prop where
  clock : P.timer r b A α (Fintype.card V) K M ≤ cap
  ticks : linearFuel b α (P.timer r b A α (Fintype.card V) K M) ≤ 3 + tickRate b α*cap
  audit : Ledger (T.run s t K M) (P.slotLaw B r G b A α s t K M) (tickRate b α) cap
  success : Q → Meets (T.run s t K M) (fun z => Printed G s t z.1) price δ

theorem deliver (T : Body P G B R O r b A α) (hc : ∀ v, 0 < c v)
    (hr : 0 < r) (ha : 1 ≤ A) (s t : V) (K : ℕ) (M : ℝ)
    {cap : ℕ} {Q : Prop} {price : ℝ}
    (ht : P.timer r b A α (Fintype.card V) K M ≤ cap)
    (hp : Q → Meets (P.slotLaw B r G b A α s t K M) (Printed G s t) price δ) :
    T.Delivers s t K M cap Q price δ := by
  have hl := T.ledger hc hr ha s t K M
  refine ⟨ht,?_,hl.recap ((P.slotBound _ _ _ _ _ _ _ _ _ _).weaken ht),
    fun q => hl.meets (hp q)⟩
  have := Nat.mul_le_mul_left (tickRate b α) ht
  unfold linearFuel
  omega

end Body

theorem Settings.Sized.timer_le (hs : P.Sized b A α N ((N:ℝ)^(-a)))
    (h : P.Ready b A α) (hn : 1 ≤ N) (ha : 0 ≤ a) (hα : 0 < α) (hc : 0 ≤ C)
    (hA : (A:ℝ) ≤ C*(widthLog N:ℝ)^k) (K : ℕ) (M : ℝ) :
    P.timer (P.repetitions b A α N ((N:ℝ)^(-a))) b A α N K M ≤
      ⌈logPrice N k α a C * Real.sqrt ((K:ℝ)*M)⌉₊ := by
  rw [timer,h.price_eq,← mul_assoc]
  exact Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right
    (hs.price.le.trans (logPrice_bound hn ha hα hc hA)) (Real.sqrt_nonneg _))

/-- One body works for all terminal pairs and distance caps after the
bank, routes and supplying oracle are fixed. Its walk requests are
finite-stage layout measurements, not raw walk-oracle circuits. -/
theorem online_bank (V : Type) [Fintype V] [LinearOrder V] [Nonempty V]
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a)
    (hc : 0 ≤ C) (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k)
    (hm : M ≤ 2*(Fintype.card V:ℝ)^2) :
    let N := Fintype.card V
    let δ := (N:ℝ)^(-a)
    let F := logPrice N k α a C
    ∃ P : Settings, P.Ready b A α ∧ P.Sized b A α N δ ∧
      ∀ (G : SimpleGraph V) (c : V → ℕ) (B : Bank V c) (U : Type) (w : ℕ)
        (R : Routes V U c w) (O : U → Word w) (hpos : ∀ v, 0 < c v),
        Routes.Supplies R O B →
        ∃ T : Body P G (doubleBank B) (Routes.double R hpos) O
            (P.repetitions b A α N δ) b A α,
          ∀ (s t : V) (K : ℕ),
            let W := OnePin.mass (cut G s (weight c))
            T.Delivers s t K (2*M) ⌈F * Real.sqrt ((K:ℝ)*(2*M))⌉₊
              (CoversGraph B G ∧ W ≤ M ∧ G.dist s t ≤ K ∧
                ∃ p : G.Walk s t, Promise p b A α)
              (F * Real.sqrt ((G.dist s t:ℝ)*(2*W))) δ := by
  intro N δ F
  have hn : 1 ≤ N := Fintype.card_pos
  obtain ⟨P,h,hs,hall⟩ := bank_price V hb hA ha ha' ha0 hc hbound hm
  obtain ⟨hd,h1⟩ := confidence_range hn ha0
  have hr := P.repetitions_pos b A α N hd h1
  refine ⟨P,h,hs,?_⟩
  intro G c B U w R O hpos hO
  obtain ⟨T⟩ := P.body G (hO.double hpos) (P.repetitions b A α N δ) b A α
  refine ⟨T,?_⟩
  intro s t K W
  apply T.deliver (fun v => Nat.mul_pos (by decide) (hpos v)) hr (hb.trans hA) s t K (2*M)
    (hs.timer_le h hn ha0 ha hc hbound K (2*M))
  exact fun q => (hall G s t c B K).2 ⟨q.1,hpos,q.2⟩

end PathPrinting.Balls
