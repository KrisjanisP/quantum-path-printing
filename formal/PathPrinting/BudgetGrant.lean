module

public import PathPrinting.BudgetBank
public import PathPrinting.LightCall

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls SimpleGraph Paid Slots

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s x y : V}
  {c : V → ℕ} {d : ℕ} {U N a M ε B : ℝ} {P : Fin 10 → Settings}
  {X : Fin 10 → ℝ} {R : Rules} {A : Kit} {z : A.Setting} {p : D.Walk x y}

theorem Readings.finest (h : Readings G (weight c) x y d U N a X) (hn : 1 ≤ N) :
    X 0 ≤ potential N X := by
  have hk : ∀ i, 0 ≤ factor N i * X i :=
    fun i => mul_nonneg (pow_nonneg (zero_le_one.trans hn) _) (h i).positive.le
  simpa [potential,factor] using Finset.single_le_sum (fun i _ => hk i) (Finset.mem_univ (0 : Fin 10))

theorem Readings.minimum (h : Readings G (weight c) x y d U N a X)
    (hc : Capacity G c) (hd : 0 < d) (hn : 1 ≤ N) : 1 ≤ 4*potential N X := by
  obtain ⟨q,_,hball,_,hm⟩ := (h 0).parent
  have hx : q x = 1 := hball x ⟨.nil,by simp,by simp⟩
  have hmass : 1 ≤ OnePin.normSq (weight c) q := by
    have hs : weight c x * (q x)^2 ≤ OnePin.normSq (weight c) q :=
      Finset.single_le_sum (f := fun v => weight c v * (q v)^2)
        (fun v _ => mul_nonneg (weight_nonneg c v) (sq_nonneg _)) (Finset.mem_univ _)
    simpa [hx] using (show 1 ≤ weight c x * (q x)^2 from by simpa [hx] using hc.one x).trans hs
  have hl := (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp (hmass.trans hm)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [(h 0).positive,h.finest hn]

def deadline (N B : ℝ) (X : Fin 10 → ℝ) := ⌈B*potential N X⌉₊

theorem Readings.round (h : Readings G (weight c) x y d U N a X)
    (hc : Capacity G c) (hd : 0 < d) (hn : 1 ≤ N) (hb : 0 ≤ B) :
    B*potential N X ≤ deadline N B X ∧ (deadline N B X:ℝ) ≤ (B+4)*potential N X := by
  have hlow := h.minimum hc hd hn
  have hround := Nat.ceil_lt_add_one (mul_nonneg hb (h.positive hn).le)
  unfold deadline
  exact ⟨Nat.le_ceil _,by linarith⟩

/-- Every backup of this invocation is assigned a new instance of this
deadline. Only the measured main exponent is needed from the setting. -/
def grant (P : Fin 10 → Settings) (A : Kit) (N B : ℝ)
    (G : SimpleGraph V) (c : V → ℕ) (x y : V) (z : A.Setting) : Paid ℕ :=
  (bank P G c x y (A.heightCap z.1)).send (deadline N B)

theorem Plan.grant_ok {δ T : ℝ} (h : Plan P A.b.n N a R.reach M ε)
    (ha : A.Fits R M δ) (hz : A.Live G c p R T z)
    (hx : G.Reachable s x) (hm : OnePin.mass (cut G s (weight c)) ≤ M) (hb : 0 ≤ B) :
    Ensures (grant P A N B G c x y z) (fun m t =>
      ∃ X, Readings G (weight c) x y p.length R.reach N a X ∧
        B*potential N X ≤ m ∧ (m:ℝ) ≤ (B+4)*potential N X ∧
        t ≤ overhead P * potential N X) ε := by
  obtain ⟨hk,hi,hb'⟩ := hz
  have hmain : A.Main R p.length z.1 := ⟨hk,hb'.main,hb'.upper⟩
  have hc : Capacity G c := hi.clock.capacity
  apply (h.bank_ok hc hx (hx.trans (p.reachable.mono hi.sub)) hm hb'.positive hb'.size
    (hb'.main.trans hb'.scale) (ha.radius hmain)).send
  rintro X t ⟨hr,ht⟩
  obtain ⟨hl,hu⟩ := hr.round hc hb'.positive h.size hb
  exact ⟨X,hr,hl,hu,ht⟩

end PathPrinting.Electrical.Ten
