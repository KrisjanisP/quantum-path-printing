module

public import PathPrinting.ClockCode
public import PathPrinting.StopPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph ClockCommand
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a M : ℕ}
  {p : G.Walk s t} {c : V → ℕ} {r : Dispatch V a}

def storedScale (e : ScaleKey V a) : Store V a → Option ℕ :=
  Flat.transfer e (fun x => savedScale x.2.1) none

theorem storedScale_at (e : ScaleKey V a) (K : Fin (Fintype.card V+1))
    (x : Dispatch.Live V a (Fintype.card V) (2*(Fintype.card V)^2)) :
    storedScale e (e (K,x)) = savedScale x.1 :=
  Flat.transfer_apply _ _ _ _

theorem Dispatch.Addressed.encoded (h : r.Addressed p c) (e : ScaleKey V a) (b : Store V a) :
    HasCode p a c (storedScale e b) ((r.withScale e).next b) := by
  by_cases hb : ∃ x, e x = b
  · obtain ⟨⟨K,x⟩,rfl⟩ := hb
    rw [storedScale_at]
    simp only [withScale,Flat.recode_apply,Flat.indexed]
    apply HasCode.relocate
    apply HasCode.relocate
    exact h.stop _ x
  · have he : (r.withScale e).next b = .halt none 0 := by
      simp [withScale,Flat.recode,Function.extend,hb]
    rw [he]
    exact ⟨.halt none 0,rfl⟩

/-- A fixed-input table, with a specific reading chosen as data at
every measurement entry. Its only mutable input is the bit vector. -/
def ClockProgram (p : G.Walk s t) (a : ℕ) (c : V → ℕ) :=
  Σ e : ScaleKey V a, ∀ b : Store V a, ClockCommand p a c (storedScale e b) (Store V a)

def ClockProgram.key (P : ClockProgram p a c) : ScaleKey V a := P.1

def ClockProgram.code (P : ClockProgram p a c) (b : Store V a) :
    ClockCommand p a c (storedScale P.key b) (Store V a) := P.2 b

def ClockProgram.machine (P : ClockProgram p a c) : ScaleMachine V a where
  load u := P.key (u.1,Dispatch.initial V a _ u.2)
  next b := (P.code b).erase

theorem ClockProgram.limited (P : ClockProgram p a c) (hu : 0 < ∑ v, c v)
    (hm : ∑ v, c v ≤ M) (b : Store V a) : (P.code b).Limited M :=
  (P.code b).limited hu hm

theorem Dispatch.Addressed.program (h : r.Addressed p c) (e : ScaleKey V a) :
    ∃ P : ClockProgram p a c, P.key = e ∧ P.machine = r.withScale e := by
  have hh := h.encoded e
  unfold HasCode at hh
  choose code he using hh
  refine ⟨⟨e,code⟩,rfl,?_⟩
  exact congrArg (Flat.Machine.mk (r.withScale e).load) (funext he)

/-- The machine is chosen once, before the distance cap, budget or
component clock bound is supplied. Tightening M below the full capacity
sum is supported by the global deadline but not by this clock theorem. -/
theorem clock_machine (hr : G.Reachable s t) (a : ℕ) (c : V → ℕ)
    (hn : 2 ≤ Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ P : ClockProgram (Classical.choice hr) a c,
      (∃ r : Dispatch V a, r.Realizes hr c ∧ P.machine = r.withScale P.key) ∧
      ScaleCompiled P.machine hr c ∧
      ∀ M, 0 < ∑ v, c v → ∑ v, c v ≤ M → ∀ b, (P.code b).Limited M := by
  obtain ⟨r,h,hc⟩ := clock_dispatcher hr a c hn ha
  obtain ⟨e⟩ := Dispatch.indexed_bits (Classical.choice hr) a _ _ ha le_rfl le_rfl
  obtain ⟨P,hk,he⟩ := hc.program e
  subst e
  exact ⟨P,⟨r,h,he⟩,he.symm ▸ h.scale_compiled (by omega) P.key,fun _ => P.limited⟩

end PathPrinting.Forest
