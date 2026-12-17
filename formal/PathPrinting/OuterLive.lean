module

public import PathPrinting.OuterTimer
public import PathPrinting.OuterMenu
public import PathPrinting.OuterStack
public import PathPrinting.PortalBits

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Paid Portal Electrical Balls Inspection

def Live {n w b : ℕ} [NeZero n] (z : Menu n w b) (P : Settings) (d : Fin n → ℕ)
    (G : SimpleGraph (Fin n)) :=
  Small (z.engine P d G) (levels w b) (fun e => SmallStage (page w b e) n P)

theorem live_start {n w b : ℕ} [NeZero n] (z : Menu n w b) (P : Settings)
    (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    Live z P d G (.start (levels w b) x y) :=
  le_rfl

/-- Every continuing installed tick preserves the live-state bounds. -/
theorem live_next {n w b : ℕ} [NeZero n] {z : Menu n w b} {P : Settings}
    {d : Fin n → ℕ} {G : SimpleGraph (Fin n)} {Q : Pricing}
    {code : Scribe.Timed Q (Fin n) (Work (Fin n) (Tag b) (State n w b P))}
    (h : (z.engine P d G).Installed code)
    {t t' : Work (Fin n) (Tag b) (State n w b P)} {v : Option (Fin n)} {m j : ℕ}
    (ht : Live z P d G t) (hs : (some (.inr (v,t')),j) ∈ (code t m).law.support) :
    Live z P d G t' := by
  rw [h.2.1 t m, Paid.timeout] at hs
  obtain ⟨⟨r,i⟩,hr,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  by_cases hi : i ≤ m
  · simp only [hi, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    exact Outer.step_small (z.engine P d G) (levels w b)
      (fun e => SmallStage (page w b e) n P) (fun _ => trivial)
      (fun e x y a b' _ _ _ _ => Portal.program_small (z.portal e) P d G x y a b') ht hr
  · simp [hi] at he

theorem duration_le (T k : ℕ) : Engine.duration T k + 2 ≤ 2^(k+1)*(T+5) := by
  have h (k : ℕ) : Engine.duration T k + (T+3) ≤ 2^k*(T+5) := by
    induction k with
    | zero => simp [Engine.duration]; omega
    | succ k ih =>
      rw [Engine.duration, pow_succ, Nat.mul_right_comm, Nat.mul_two]
      omega
  calc
    Engine.duration T k + 2 ≤ Engine.duration T k + (T+3) := by omega
    _ ≤ 2^k*(T+5) := h k
    _ ≤ 2^(k+1)*(T+5) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem lim_le {n w b : ℕ} [NeZero n] (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) (e : Tag b) :
    Portal.ticks (page w b e) n+1+1 ≤ 2^(50*Thin.Grid.bits b) := by
  let h := Thin.Grid.bits b
  have hh : 1 ≤ h := by dsimp [h, Thin.Grid.bits]; omega
  have hf : (page w b e).Fits n := Sheet.fit hn hw (height_le e) ⟨_,rfl⟩
  have ht : (page w b e).ticks n+1 ≤ 2^(40*h) := (Portal.stage_sizes hf).2
  have ht' : (page w b e).ticks n+2 ≤ 2^(40*h+1) := by
    rw [pow_succ, Nat.mul_two]
    have h1 : 1 ≤ (2 : ℕ)^(40*h) := Nat.one_le_pow _ _ (by decide)
    omega
  have hw' : Portal.width w ≤ 2^(h+1) := by
    calc
      Portal.width w = 2*(w+1) := by unfold Portal.width; omega
      _ ≤ 2*2^h := Nat.mul_le_mul_left _ (Thin.Grid.grid_input hw)
      _ = 2^(h+1) := (pow_succ' _ _).symm
  have h4 : 4 ≤ (2 : ℕ)^(41*h+2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 41*h+2 by omega)
  calc
    Portal.ticks (page w b e) n+1+1 = Portal.width w*((page w b e).ticks n+2)+4 := by
      simp only [Portal.ticks]
    _ ≤ 2^(h+1)*2^(40*h+1)+4 := Nat.add_le_add_right (Nat.mul_le_mul hw' ht') _
    _ = 2^(41*h+2)+4 := by rw [← pow_add, show h+1+(40*h+1) = 41*h+2 by omega]
    _ ≤ 2^(41*h+2)+2^(41*h+2) := Nat.add_le_add_left h4 _
    _ = 2^(41*h+2+1) := by rw [pow_succ (2 : ℕ) (41*h+2), Nat.mul_two]
    _ ≤ 2^(50*h) := Nat.pow_le_pow_right (by decide) (by omega)

end PathPrinting.Blocks.Outer
