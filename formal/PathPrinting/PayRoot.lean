module

public import PathPrinting.PaySelect
public import PathPrinting.PayScript
public import PathPrinting.PayDry
public import PathPrinting.PayTimed
public import PathPrinting.PrintRoot

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open SimpleGraph Paid

variable {V I : Type} [Fintype V] [DecidableEq V] {k : ℕ}
  (C : Scheme) (hp : 0 < C.A.P.shots) (hk : C.A.units ≤ k)
  (G : SimpleGraph V) (c : V → ℕ) (slots : List I)
include hp hk

/-- In the frame induction all children, ordinary and speculative,
use the *same* exchange rate. Each new preparation finances only its
own additional observations. No assumption on a dry reply is needed. -/
theorem build_priced (n : ℕ) (D : SimpleGraph V) (hd : D ≤ G) (read : Fetch V I) (x y : V) :
    Script.Priced (Shot G c) (k+1) (C.build G c slots n D read x y) := by
  induction n generalizing D read x y with
  | zero => trivial
  | succ n ih =>
    simp only [build]
    split
    · trivial
    · let F := C.build G c slots n
      let r := Script.runner F (Script.fuel n) C.fee
      have hh (m : ℕ) (e f j : D.edgeSet) :
          Subsidy (Shot G c) (k+1) 0 (r.attempt D read x y C.A.b.n m e f j) := by
        let a := Runner.remove read j.val
        have hs := (Script.load_payable (Shot G c) (k+1) a).surcharge 1
        exact dry_code hs (Nat.succ_pos k) (Script.fuel n)
          (r.start (D.deleteEdges {j.val}) x y)
          (ih _ ((D.deleteEdges_le _).trans hd) a x y) m C.fee a x y e.val f.val C.A.b.n
      refine ⟨(C.A.online_code hd hp hk c x y C.R read r (C.issue G c x y)
        (Ten.grant_code C.P C.A C.N C.B G c x y) hh).send (locate slots read),?_⟩
      rintro (_|a)
      · trivial
      · have he := (D.deleteEdges_le {s(a.src,a.dst)}).trans hd
        exact (ih _ he _ x a.src).pipe (q := .put a (F _ _ a.dst y)) (ih _ he _ a.dst y)

abbrev TimedWriter (G : SimpleGraph V) (c : V → ℕ) (I : Type) :=
  Scribe.Timed (Shot G c) V (Option (Script.Loader V I))

/-- A single timed controller for all public cutoffs. Every request
is affordable before issue. Scaling preserves every write made before
an abort, not just the successful observations. -/
theorem timed (s t : V) (read : Fetch V I) :
    ∃ r : TimedWriter G c I, (∀ x m, (r x m).Within m) ∧
      ∀ a K M, Scribe.execute r ((C.printer G c slots).fuel+1) none
        ((k+1)*C.deadline a (Fintype.card V) K M) =
        stretch (k+1) (C.program a G c s t slots read K M) := by
  let w := C.printer G c slots
  have hl := (Script.load_payable (Shot G c) (k+1) read).surcharge 1
  have hr := beginAt_payable (vertices_payable hl) s (u := w.start G s t)
    (C.build_priced hp hk G c slots (2*C.depth) G le_rfl read s t)
  obtain ⟨r,hw,he⟩ := hr.timed (Nat.succ_pos k)
  exact ⟨r,hw,fun a K M => he _ none (by simp) _⟩

end PathPrinting.Electrical.Scheme
