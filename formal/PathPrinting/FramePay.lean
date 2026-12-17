module

public import PathPrinting.FrameNest

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid SimpleGraph Ten

variable {V I : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
  (c : V → ℕ) (slots : List I) {C : Scheme} {k : ℕ}

theorem step_payable (hp : 0 < C.A.P.shots) (hk : C.A.units ≤ k) (d : ℕ)
    {D : SimpleGraph V} (hd : D ≤ G) (a : Fetch V I) :
    Scribe.Payable (Shot G c) (k+1) (step (reference C G c slots d) D a) (fun _ => True) := by
  refine ⟨?_,by intros; trivial⟩
  rintro ⟨_|⟨x,y⟩,l,hl⟩ _
  · exact Subsidy.zero.mp (Subsidy.ret _ _ _ _)
  simp only [step]
  split
  · exact Subsidy.zero.mp (Subsidy.ret _ _ _ _)
  next hxy =>
    split
    next he =>
      let j := d-(l.length+1)
      have h := C.build_priced hp hk G c slots (j+1) (graph D l)
        ((graph_le D l).trans hd) (access a l) x y
      simp only [Scheme.build,hxy,↓reduceIte,Script.Priced] at h
      exact Subsidy.zero.mp (h.1.send _)
    · exact Subsidy.zero.mp (Subsidy.ret _ _ _ _)

variable {R : Rules} {g n : ℕ} {β α : ℝ} (s t : V) (read : Fetch V I)

theorem machine_payable (h : Public R g n β α) (d : ℕ) {D : SimpleGraph V} (hd : D ≤ G) :
    Scribe.Payable (Shot G c) (exchange n)
      ((machine G c slots R g n d).writer D read) (fun _ => True) := by
  rw [machine_eq G c slots h]
  have hp : 0 < (driver R g n).A.P.shots :=
    (h.window.precise h.fixed.fit le_rfl 1).1.count
  exact (step_payable G c slots hp (h.units_bound 0 0 1) d hd read).surcharge 1

abbrev root (R : Rules) (g n : ℕ) :=
  source G read s t (machine G c slots R g n (2*(driver R g n).depth))

abbrev Writer (R : Rules) (g n : ℕ) (G : SimpleGraph V) (c : V → ℕ) (I : Type) :=
  Scheme.TimedState G c (State V I (2*(driver R g n).depth))

/-- In addition to the public deadlines, require tickwise implementation
for every state and residual budget, and equality at every source cutoff. -/
structure Executes (R : Rules) (g n : ℕ) (G : SimpleGraph V) (c : V → ℕ)
    (slots : List I) (s t : V) (read : Fetch V I) (r : Writer R g n G c I) : Prop where
  implements : (driver R g n).Implements G c s t slots read n r
  tick : ∀ u m, (r u m).law = (stretch (exchange n) (root G c slots s t read R g n u)).timeout m
  stopped : ∀ k m, Scribe.execute r k none (exchange n*m) =
    stretch (exchange n) ((source G read s t
      (baseline (driver R g n) G c slots (2*(driver R g n).depth))).limited k none m)

theorem compile (h : Public R g n β α) :
    ∃ r : Writer R g n G c I, Executes R g n G c slots s t read r := by
  let d := 2*(driver R g n).depth
  let w := machine G c slots R g n d
  have hp := machine_payable G c slots read h d le_rfl
  have hs : Scribe.Payable (Shot G c) (exchange n)
      (root G c slots s t read R g n) (fun _ => True) := by
    simpa only [root,source,implies_true] using
      beginAt_payable (vertices_payable hp) s (u := w.start G s t) trivial
  obtain ⟨r,hw,hl⟩ := hs.compile
  have he (k m : ℕ) := hs.execute_scaled (Nat.succ_pos _) hl k none trivial m
  have ht (k m : ℕ) : Scribe.execute r k none (exchange n*m) =
      stretch (exchange n) ((source G read s t (baseline (driver R g n) G c slots d)).limited
        k none m) := by
    rw [he,root,machine_source G c slots h]
  exact ⟨r,⟨hw,fun K M => ht _ _⟩,fun u => hl u trivial,ht⟩

end PathPrinting.Electrical.Spool
