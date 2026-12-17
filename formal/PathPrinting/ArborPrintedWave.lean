module

public import PathPrinting.ArborTotalPulse
public import PathPrinting.ArborImprint

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open scoped Classical

variable {n a p d D r l : ℕ} {A T Z X : Type}

private theorem pair_quiet (e : Bool ↪ Word d) (neg : Bool) (x : Word d) :
    (scanPair e neg).run (true,x) = 0 := by
  rw [scanPair_run]
  apply Ripple.inject_outside
  rintro ⟨i,h⟩
  exact Bool.false_ne_true (congrArg Prod.fst h)

/-- Every generated loader has a clean coin after the final gate,
including the dummy antisymmetric pair used on coincident pins. -/
theorem Front.choose_quiet (p q : ℕ) (hu : 0 < digits n) (m : Mount n) :
    let c := (choose p q hu m).loader
    ∀ x, (Primer.program c).foldl (fun z g => g.act z) (blank _) (true,x) = 0 := by
  intro c x
  rw [Primer.program_run]
  unfold c at *
  revert x
  cases m with
  | one v t =>
    intro x
    let e := pinWords (names n) p q (fun _ : Unit => v) (Function.injective_of_subsingleton _)
    change (PinProgram.single (e ())).run (true,x) = 0
    rw [PinProgram.single_eq e]
    apply Ripple.inject_outside
    rintro ⟨i,h⟩
    exact Bool.false_ne_true (congrArg Prod.fst h)
  | two v w neg =>
    by_cases h : v = w
    · rw [choose,dite_eq_left h]
      exact pair_quiet (idlePins hu) true
    · rw [choose,dite_eq_right h]
      exact pair_quiet (pinWords (names n) p q (pairPins v w) (pair_inj h)) neg

variable {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  (L : Ingress.Leads P C) (s : Fin n) (O : A → Word r)
  (W : Word (digits n+Nat.clog 2 D) → Word r) (ha : a+22 ≤ digits n)
  (J : Line n a X) (h : J.Ready)

/-- The two equalities concern the same turn used by `judged`. The
first is on all coefficients of the enlarged register, the second is
the desired head action including the disabled sector. -/
def Line.Operates : Prop :=
  let t := J.imprint D (Fin.pos s) ha h
  let F := Screen.guard (Line.positive ha) t.2.1
  let S := L.reader F s t.1
  let w := fun y : Ingress.Socket Z (Screen.Store (population n) a)
    (digits n) (Nat.clog 2 D) (Ingress.cells t.1) => Selector.raw W y.1
  let H := (J.decode D (Fin.pos s) ha h).face (naming n)
  let g := Halo.pulse (naming n) t.2.2 t.1 S w
  (∀ on x, Halo.extended (naming n) t.2.2 t.1 on S w (Halo.fresh t.1 S x) =
    Halo.fresh t.1 S (g.2 on x) ∧ g.2 on x = if on then H.step B O s x else x) ∧
  (∀ x, (L.indicate F s t.1 (Selector.raw W)).2 x = H.emit B O s x) ∧
  (∀ x, (Primer.program (J.front (Nat.clog 2 D) (Line.positive ha)).loader).foldl
    (fun z op => op.act z) (blank _) (true,x) = 0)

theorem Line.operates [DecidableEq A] [Fintype Z] (hc : C.Fits)
    (hw : ∀ i, W (P.address i) = O i) : J.Operates L s O W ha h := by
  let t := J.imprint D (Fin.pos s) ha h
  let F := Screen.guard (Line.positive ha) t.2.1
  let V := J.decode D (Fin.pos s) ha h
  have hf : F.Agrees (naming n) V.keep := J.screen_agrees D (Fin.pos s) ha h
  refine ⟨fun on x => ⟨L.pulse_docked F s t.2.2 t.1 hc hf O W hw on x,
    L.pulse_step F s t.2.2 t.1 hc hf O W hw (J.imprint_agrees D (Fin.pos s) ha h) on x⟩,
    ?_, Front.choose_quiet _ _ _ _⟩
  intro x
  have he := (L.docked F s V.mark hc hf t.1 O W hw true (ready _ r l (x,zero _))).2
  change (L.indicate F s t.1 (Selector.raw W)).2 x =
    (t.1.face (naming n) V.keep V.mark).emit B O s x
  simp only [Ingress.Leads.indicate,he,Halo.endpoints_eq,t.1.finish_eq (naming n) V.keep V.mark,
    Head.output]

end PathPrinting.Forest.Arbor
