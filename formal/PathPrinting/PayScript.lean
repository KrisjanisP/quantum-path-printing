module

public import PathPrinting.PayAllow
public import PathPrinting.PrintCompose
public import PathPrinting.BudgetGuard

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Script
open Paid
variable {V I : Type}

def Priced (Q : Pricing) (k : ℕ) : Script V I → Prop
  | .halt _ => True
  | .put _ p => Priced Q k p
  | .ask law f => Subsidy Q k 0 law ∧ ∀ z, Priced Q k (f z)

theorem Priced.pipe {Q : Pricing} {k : ℕ} {p q : Script V I}
    (h1 : Priced Q k p) (h2 : Priced Q k q) : Priced Q k (p.pipe q) := by
  induction p with
  | halt b => cases b <;> simp [Script.pipe, Priced, h2]
  | put a p ih => exact ih h1
  | ask law f ih => exact ⟨h1.1, fun z => ih z (h1.2 z)⟩

theorem load_payable (Q : Pricing) (k : ℕ) (read : Fetch V I) :
    Scribe.Payable Q k (load read) (fun f => Priced Q k (f read)) := by
  constructor
  · intro f hf
    cases hp : f read with
    | halt b =>
      simp only [load, hp, step]
      exact Subsidy.zero.mp ((Subsidy.ret Q k 0 _).send _)
    | put a p =>
      simp only [load, hp, step]
      exact Subsidy.zero.mp ((Subsidy.ret Q k 0 _).send _)
    | ask law g =>
      simp only [hp, Priced] at hf
      simp only [load, hp, step]
      exact Subsidy.zero.mp ((hf.1.send _).send _)
  · intro f hf v y t hz
    cases hp : f read with
    | halt b =>
      simp [load, hp, step, send, ret] at hz
    | put a p =>
      simp only [hp, Priced] at hf
      simp [load, hp, step, send, ret] at hz
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hz
      exact hf
    | ask law g =>
      simp only [hp, Priced] at hf
      simp only [load, hp, step, send, PMF.map_comp, Function.comp_def] at hz
      obtain ⟨⟨z,i⟩, hs, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hy : (fun _ => g z) = y := by
        have := congrArg Prod.fst he
        cases this
        rfl
      rw [← hy]
      exact hf.2 z

end PathPrinting.Electrical.Script

namespace PathPrinting.Electrical
open Paid
variable {V I S : Type} {Q : Pricing} {k : ℕ}

theorem vertices_payable {step : Scribe (Arrow V I) S} {ok : S → Prop}
    (h : Scribe.Payable Q k step ok) : Scribe.Payable Q k (vertices step) ok := by
  constructor
  · intro x hx
    have hh := (Subsidy.zero.mpr (h.builds x hx)).send (fun
      | .inl b => .inl b
      | .inr (a,t) => .inr (a.map Arrow.dst,t) : Tick (Arrow V I) S → Tick V S)
    exact Subsidy.zero.mp hh
  · intro x hx v y t hz
    simp only [vertices, send] at hz
    obtain ⟨⟨z,i⟩, hs, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    cases z with
    | inl b => simp at he
    | inr w =>
      obtain ⟨a,s⟩ := w
      simp only at he
      have hy : s = y := by cases he; rfl
      subst s
      exact h.closed x hx _ _ _ hs

theorem beginAt_payable {step : Scribe V S} {ok : S → Prop}
    (h : Scribe.Payable Q k step ok) (x : V) {u : S} (hu : ok u) :
    Scribe.Payable Q k (beginAt step x u) (fun o => ∀ s, o = some s → ok s) := by
  constructor
  · intro o ho
    cases o with
    | none =>
      simp only [beginAt, stretch, PMF.pure_map, mul_one]
      exact Builds.pure Q _ _
    | some s =>
      have hh := (Subsidy.zero.mpr (h.builds s (ho s rfl))).send (fun
        | .inl b => .inl b
        | .inr (a,w) => .inr (a,some w) : Tick V S → Tick V (Option S))
      exact Subsidy.zero.mp hh
  · intro o ho v y t hz s he
    cases o with
    | none =>
      simp [beginAt] at hz
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hz
      cases he
      exact hu
    | some w =>
      simp only [beginAt, send] at hz
      obtain ⟨⟨z,i⟩, hs, hz'⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      cases z with
      | inl b => simp at hz'
      | inr a =>
        obtain ⟨a,r⟩ := a
        have hy : some r = y := by cases hz'; rfl
        rw [← hy] at he
        cases he
        exact h.closed w (ho w rfl) _ _ _ hs

end PathPrinting.Electrical
