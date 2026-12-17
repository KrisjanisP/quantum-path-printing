module

public import PathPrinting.SharedLog
public import PathPrinting.SharedWriter

@[expose] public section
noncomputable section
namespace PathPrinting
open Paid SimpleGraph

/-- Every tick uses the common scale. There is no child-by-child
rounding and partial output survives a timeout at the outer deadline. -/
theorem Scribe.absolute_scaled {V S : Type} {P : Inventory} {d k : ℕ} (D : Observer P.price)
    {step : Scribe V S} (j : ∀ s, Job P d k 0 (step s)) (hk : 0 < k)
    (fuel : ℕ) (s : S) (m : ℕ) :
    (absolute D (fun u => (j u).code) (k*m) fuel s 0).send Prod.fst =
      stretch k (step.limited fuel s m) := by
  have h : Payable P.price k step (fun _ => True) :=
    ⟨fun u _ => ⟨(j u).code.flat,(j u).law⟩,by intros; trivial⟩
  rw [absolute_law _ _ _ _ _ _ (Nat.zero_le _),Nat.sub_zero]
  apply h.execute_scaled hk _ _ _ trivial
  intro u _ b
  simp only [relative,Recipe.trim_law,Job.law]

namespace Electrical
open Schedule Ten
variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  (S : Socket G I) (c : V → ℕ)

/-- The two columns count turns and unit requests. The latter include
both endpoint flips and verifier reads, split again in `DriverMeter`. -/
def Mounted.observer : Observer (Mounted S c) where
  read {X p w} _ := p.map fun x => (x,Shot.counters w)
  law _ := by rw [PMF.map_comp]; exact PMF.map_id _
  bound {X p w} _ z hz := by
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    by_cases hw : w = 1 <;> simp [Shot.counters,hw]

theorem Mounted.sample_count {D : SimpleGraph V} (hd : D ≤ G) (C : Dial V) (hc : C.c = c)
    (x y : V) (hne : x ≠ y) (q : ℕ) :
    (observer S c).read (.sample D hd C hc x y hne q) =
      (S.feed D C x y (2^q)).map fun z => (z,steps (tick C.i) C.P.bits,0) := by
  simp only [observer,Shot.walk_counters (tick_ge _)]

theorem Mounted.ordinary_count {X μ w} (h : Shot G c X μ w) :
    (observer S c).read (.ordinary h) = (Shot.observer G c).read h := rfl

theorem Mounted.verify_count (x : V) (i : I) :
    (observer S c).read (.verify x i) = PMF.pure ((S.ask x i).map Prod.fst,0,1) := by
  simp only [observer,PMF.pure_map]
  rfl

namespace Spool
variable [DecidableEq V] {R : Rules} {g n : ℕ} {β α : ℝ} (h : Public R g n β α)
  (s t : V) (a : Fetch V I)

def agenda (u : Option (State V I (2*(driver R g n).depth))) :=
  (sourceJob S c h s t a u).code

include h in
theorem agenda_law (fuel m : ℕ) :
    (Scribe.absolute (Mounted.observer S c) (agenda S c h s t a)
      (exchange n*m) fuel none 0).send Prod.fst =
      stretch (exchange n) ((stream S c s t a R g n).limited fuel none m) :=
  Scribe.absolute_scaled _ (sourceJob S c h s t a) (Nat.succ_pos _) _ _ _

include h in
theorem agenda_reference (ha : Numbering G a S.slot) (l : List I) (hl : ∀ i, i ∈ l)
    (fuel m : ℕ) :
    (Scribe.absolute (Mounted.observer S c) (agenda S c h s t a)
      (exchange n*m) fuel none 0).send Prod.fst =
      stretch (exchange n) ((source G a s t
        (baseline (driver R g n) G c l (2*(driver R g n).depth))).limited fuel none m) := by
  rw [agenda_law,stream,carrier_source c R g n S.reads hl _ le_rfl ha,
    machine_source G c l h]

end Spool
end Electrical
end PathPrinting
