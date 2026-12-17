module

public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

variable {X Y S V : Type}

def silent (p : Paid X) (d : ℕ) (f : X → ℕ → Paid (Option Bool × List V)) :
    Paid (Option Bool × List V) :=
  p.bind fun z => if z.2 ≤ d then (f z.1 (d-z.2)).map (fun w => (w.1,z.2+w.2))
    else PMF.pure ((none,[]),d)

theorem silent_ret (x : X) (d : ℕ) (f : X → ℕ → Paid (Option Bool × List V)) :
    silent (Paid.ret x) d f = f x d := by
  simp [silent, Paid.ret]
  exact PMF.map_id _

theorem silent_congr (p : Paid X) (d : ℕ) {f g : X → ℕ → Paid (Option Bool × List V)}
    (h : ∀ x i, (x,i) ∈ p.support → i ≤ d → f x (d-i) = g x (d-i)) :
    silent p d f = silent p d g := by
  unfold silent
  ext z
  simp only [PMF.bind_apply]
  apply tsum_congr
  rintro ⟨x,i⟩
  by_cases hs : (x,i) ∈ p.support
  · by_cases hi : i ≤ d
    · simp [hi, h x i hs hi]
    · simp [hi]
  · have hz : p (x,i) = 0 := by simpa using hs
    simp [hz]

theorem silent_seq (p : Paid X) (q : X → Paid Y) (d : ℕ)
    (f : Y → ℕ → Paid (Option Bool × List V)) :
    silent (p.seq q) d f = silent p d (fun x c => silent (q x) c f) := by
  unfold silent Paid.seq
  rw [PMF.bind_bind]
  congr 1
  funext x
  rw [PMF.map_bind]
  by_cases hx : x.2 ≤ d
  · simp only [hx, ↓reduceIte]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    congr 1
    funext y
    by_cases hy : y.2 ≤ d - x.2
    · have hxy : x.2 + y.2 ≤ d := by omega
      simp only [hy, hxy, ↓reduceIte]
      have heq : d - (x.2 + y.2) = d - x.2 - y.2 := by omega
      rw [heq, PMF.map_comp]
      congr 1
      funext w
      simp [Nat.add_assoc]
    · have hxy : ¬ x.2 + y.2 ≤ d := by omega
      have heq : x.2 + (d - x.2) = d := by omega
      simp [hy, hxy, PMF.pure_map, heq]
  · simp only [hx, ↓reduceIte]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    have hconst : (fun y : Y × ℕ =>
        if (y.1, x.2 + y.2).2 ≤ d then
          (f (y.1, x.2 + y.2).1 (d - (y.1, x.2 + y.2).2)).map
            (fun w => (w.1, (y.1, x.2 + y.2).2 + w.2))
        else PMF.pure ((none, []), d)) = fun _ => PMF.pure ((none, []), d) := by
      funext y
      have : ¬ x.2 + y.2 ≤ d := by omega
      simp [this]
    rw [hconst, PMF.bind_const]

theorem limited_silent {step : Scribe V S} {s : S} {p : Paid X} {g : X → S}
    (h : step s = p.send (fun x => .inr (none,g x))) (k d : ℕ) :
    step.limited (k+1) s d = silent p d (fun x => step.limited k (g x)) := by
  rw [limited, h]
  unfold Paid.timeout Paid.send silent
  rw [PMF.map_comp, PMF.bind_map]
  congr 1
  funext z
  by_cases hz : z.2 ≤ d
  · simp [hz, keep]
  · simp [hz]

end PathPrinting.Scribe
