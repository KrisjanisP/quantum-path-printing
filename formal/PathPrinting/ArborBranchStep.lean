module

public import PathPrinting.ArborTallyStep
public import PathPrinting.ArborCascade
public import PathPrinting.ArborController

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue CutPlan

abbrev ExitToken (H : Type) := Option H × Option (Option H)
abbrev SaveToken (H : Type) := Option H × Option (Option H × Option (Option H))
abbrev DownToken (V : Type) [Fintype V] (a : ℕ) (H : Type) :=
  ExitToken H × Option (TallyState V a × Option (SaveToken H))
abbrev AcrossToken (H : Type) := ExitToken H × Option (Option H)

variable {V H : Type} [Fintype V] {a : ℕ}

abbrev uniformDecoder (decode : ∀ i : Call V a, H → Reply i) :
    Decoder (alphabet V a) :=
  ⟨fun _ => H,decode⟩

variable (decode : ∀ i : Call V a, H → Reply i)

def askStep (i : Call V a) :
    Stepper (uniformDecoder decode).menu (Reply i) (Option H) :=
  (Stepper.read (uniformDecoder decode).menu i).map (decode i)

theorem askStep_realizes (i : Call V a) :
    (askStep decode i).Realizes ((uniformDecoder decode).project (ask i)) :=
  (Stepper.read_realizes _ _).map _

private theorem branch_project_post {Ω X Y : Type} {q : Menu Ω} (d : Decoder q)
    (t : Dialogue q X) (f : X → Y) : d.project (t.post f) = (d.project t).post f := by
  rw [Dialogue.post,d.project_bind]
  rfl

variable (b : Setup V) (T : ℕ) (z : Symbol V a)
  (s : Frames V a) (A : Dates V a) (x : V)

def exitStep : Stepper (uniformDecoder decode).menu (Option (V × V)) (ExitToken H) :=
  let q := (uniformDecoder decode).menu
  if s.isEmpty then Stepper.done (q := q) (none,none) none else
    match saved s with
    | none =>
      (askStep decode (.edge ⟨T,z,A,0,x⟩ (.escape s.length) x b.t)).store
        (fun h => (h,none)) Prod.fst
    | some (j,k) =>
      let u := Site.mk T z A j x
      (askStep decode (.read u k)).bind fun r =>
        match b.decode r with
        | none => Stepper.done (q := q) none none
        | some v => askStep decode (.edge u (.escape s.length) x v)

theorem exitStep_realizes :
    (exitStep decode b T z s A x).Realizes ((uniformDecoder decode).project (exit b T z s A x)) := by
  unfold exitStep exit
  by_cases hs : s.isEmpty
  · simp only [ite_eq_left hs]
    exact Stepper.done_realizes _ _
  · simp only [ite_eq_right hs]
    cases saved s with
    | none => exact (askStep_realizes decode _).store (fun _ => rfl)
    | some jk =>
      obtain ⟨j,k⟩ := jk
      simp only [Decoder.project_bind]
      refine (askStep_realizes decode _).bind fun r => ?_
      cases b.decode r with
      | none => exact Stepper.done_realizes _ _
      | some v => exact askStep_realizes decode _

variable (check : ℕ → Symbol V a → Dates V a → ℕ → Sym2 V → Bool)

def saveStep (e : Option (V × V)) :
    Stepper (uniformDecoder decode).menu (Option (Label V a)) (SaveToken H) :=
  let q := (uniformDecoder decode).menu
  match e with
  | none => Stepper.done (q := q) (none,none) none
  | some (u,v) =>
    if check T z A (latest s) s(u,v) then Stepper.done (q := q) (none,none) none else
      let old := Site.mk T z A (latest s) x
      let now := Site.mk T z A s.length x
      (askStep decode (.estimate old)).bind fun U =>
        (askStep decode (.estimate now)).bind fun B =>
          askStep decode (.tag old u v U B)

theorem saveStep_realizes (hc : check = checkBlock b (a := a)) (e : Option (V × V)) :
    (saveStep decode T z s A x check e).Realizes
      ((uniformDecoder decode).project (save b T z s A x e)) := by
  subst check
  rcases e with _ | ⟨u,v⟩
  · exact Stepper.done_realizes _ _
  · by_cases hb : checkBlock b T z A (latest s) s(u,v)
    · simp only [saveStep,save,ite_eq_left hb]
      exact Stepper.done_realizes _ _
    · simp only [saveStep,save,ite_eq_right hb,Decoder.project_bind]
      exact (askStep_realizes decode _).bind fun _ =>
        (askStep_realizes decode _).bind fun _ => askStep_realizes decode _

def crossStep (y : V) :
    Stepper (uniformDecoder decode).menu (Option (V × V)) (Option H) :=
  askStep decode (.edge ⟨T,z,A,s.length,x⟩ (.batch (tallyStep.marked A (s.length+1))) x y)

theorem crossStep_realizes (y : V) :
    (crossStep decode T z s A x y).Realizes
      ((uniformDecoder decode).project (cross b T z s A x y)) :=
  askStep_realizes decode _

def downStep : Stepper (uniformDecoder decode).menu (Move b.s T a) (DownToken V a H) :=
  let d := uniformDecoder decode
  let B : ℕ := (2^baseLog (Fintype.card V))^16
  (exitStep decode b T z s A x).bind fun e =>
    (tallyStep d b T z s A x (lastOf b.t e)).bind fun t =>
      (saveStep decode T z s A x check e).map fun k =>
        if 0 < t.2 ∧ t.2 ≤ 1 + rows V a * B then
          some (⟨.enter,⟨t.2,k⟩ :: s,t.1,x⟩,[])
        else none

theorem downStep_realizes (hc : check = checkBlock b (a := a)) :
    (downStep decode b T z s A x check).Realizes
      ((uniformDecoder decode).project (down b T z s A x)) := by
  unfold downStep down
  simp only [Decoder.project_bind,branch_project_post]
  exact (exitStep_realizes decode b T z s A x).bind fun e =>
    (tallyStep_realizes (uniformDecoder decode) b T z s A x (lastOf b.t e)).bind fun _ =>
      (saveStep_realizes decode b T z s A x check hc e).map _

def acrossStep (n : ℕ) (k : Option (Label V a)) :
    Stepper (uniformDecoder decode).menu (Move b.s T a) (AcrossToken H) :=
  (exitStep decode b T z s A x).bind fun e =>
    (crossStep decode T z s A x (lastOf b.t e)).map fun o =>
      o.map fun v => (⟨.enter,⟨n+1,k⟩ :: s,A,v.2⟩,[v.2])

theorem acrossStep_realizes (n : ℕ) (k : Option (Label V a)) :
    (acrossStep decode b T z s A x n k).Realizes
      ((uniformDecoder decode).project (across b T z n k s A x)) := by
  unfold acrossStep across
  simp only [Decoder.project_bind,branch_project_post]
  exact (exitStep_realizes decode b T z s A x).bind fun e =>
    (crossStep_realizes decode b T z s A x (lastOf b.t e)).map _

end PathPrinting.Forest.Arbor
