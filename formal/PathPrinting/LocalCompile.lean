module

public import PathPrinting.LocalCompose
public import PathPrinting.LocalModel

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Machine
variable {I A H B C V : Type} [Fintype I] [Fintype B] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : Machine I A H B C V)

/-- One branch label per possible local transcript. Unused suffixes
have one nonzero choice, even when a query or a halt occurs immediately. -/
def assemble : (j : ℕ) → Option C → Stage (Bank I H) (Strip B j) C V
  | 0, s => Stage.idle (fun _ => m.pad) s
  | j+1, s =>
    match s.bind m.instruction with
    | none => Stage.idle (fun _ => m.pad) s
    | some g => g.chain (assemble j)

theorem assembled (j : ℕ) {f : Reward I H C V} (hf : ∀ z, f z 0 = 0)
    (s : Option C) (w : List V) (v : Bank I H) :
    (m.assemble j s).eval w v f = m.gap j f (s,w) v := by
  induction j generalizing s w v with
  | zero => exact Stage.eval_idle _ _ _ _ hf
  | succ j ih =>
    simp only [assemble,gap]
    cases hs : s.bind m.instruction with
    | none => exact Stage.eval_idle _ _ _ _ hf
    | some g =>
      rw [Stage.eval_chain]
      simp only [ih]

/-- A local instruction still pending after the gap is a timeout. It
stays live for the halt test, with no further computation or writes. -/
def following (j : ℕ) (c : C) : Stage (Bank I H) (Strip B j) C V :=
  match m.instruction c with
  | none => m.assemble j (m.after c)
  | some _ => Stage.idle (fun _ => m.pad) (some c)

def press (j : ℕ) : Press I A H (Strip B j) C V where
  prepare l := (m.assemble j m.init).op l m.start
  normalized := by rw [Stage.energy,m.normalized,one_pow]
  beginAt := (m.assemble j m.init).out
  query c a :=
    match m.instruction c with
    | some _ => LinearIsometryEquiv.refl ℂ H
    | none => m.query c a
  split c := (m.following j c).op
  complete c := (m.following j c).complete
  reply c := (m.following j c).out
  pad _ := m.pad

end PathPrinting.Deferred.Machine
