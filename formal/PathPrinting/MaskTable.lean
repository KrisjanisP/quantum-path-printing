module

public import PathPrinting.SerialMask
public import PathPrinting.AccessRecipe
public import PathPrinting.IndexAdapters

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical
open scoped GraphFlow

variable {V S X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w j D : ℕ} {T : Option ℕ} {μ : PMF X}
  {P : Ports G j} {lab : V ↪ Word (Nat.clog 2 (Fintype.card V))}

namespace ClockReading
variable (z : ClockReading p (a+5) (fun _ => slotCapacity D) T X μ w)
  (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))

def maskWord : Word (maskWidth (Fintype.card V) a) :=
  (maskCodec ht ha).put (z.fields.1.numbered,z.fields.2.numbered)

theorem maskWord_eq :
    let d := z.maskWord ht ha
    (fun x y => maskKeep ht ha d (vertexNumber V x) (vertexNumber V y)) = z.edges.keep ∧
      (fun x => maskMark ht ha d (Nat.clog 2 D) (vertexNumber V x)) =
        z.target.test (fun _ => slotCapacity D) := by
  obtain ⟨he,hv⟩ := z.fields_eq (by omega)
  dsimp only [maskKeep,maskMark,maskWord]
  rw [maskCodec_roundtrip]
  constructor
  · funext x y
    rw [CutFields.scan_eq,FilterData.numbered_eq,he]
  · funext x
    rw [TagFields.scan_eq]
    exact (TargetData.numbered_eq _ (fun _ => slotCapacity D) x).trans (congrFun hv x)

end ClockReading

/-- A word witnesses both predicates for a fitted read. Each interpreter
sees only the size parameters, scale, word, and binary vertex IDs. -/
def ClockCommand.Binary (ht : T.getD 0 ≤ 8*Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) (j : ℕ) :
    (q : ClockCommand p a (fun _ => slotCapacity D) T S) → q.ModuleAt j → Prop
  | .read z _, b =>
    let d := z.maskWord ht ha
    let keep := fun x y => maskKeep ht ha d (vertexNumber V x) (vertexNumber V y)
    let mark := fun x => maskMark ht ha d (Nat.clog 2 D) (vertexNumber V x)
    b.deck.face.Uses keep mark ∧ Adapter.Keeps G z.readout.G keep ∧
      {x | mark x = true} = z.readout.target
  | _, _ => True

theorem ClockCommand.Installed.binary {q : ClockCommand p a (fun _ => slotCapacity D) T S}
    {b : q.ModuleAt j} (h : q.Installed P lab b) (ht : T.getD 0 ≤ 8*Fintype.card V)
    (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) : q.Binary ht ha j b := by
  cases q with
  | read z next =>
    change z.Device j at b
    change b.Valid P lab at h
    obtain ⟨he,hv⟩ := z.maskWord_eq ht ha
    simp only [Binary,he,hv]
    exact ⟨h.masks,z.keeps (by omega),
      (congrArg (fun f : V → Bool => {x | f x = true}) hv).trans z.target_eq⟩
  | _ => trivial

theorem ClockProgram.Fitted.binary {C : ClockProgram p a (fun _ => slotCapacity D)}
    {E : C.Devices j} (h : C.Fitted P lab E) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    let n := Fintype.card V
    maskWidth n a ≤ accessWidth (a+5)*Nat.clog 2 n ∧
      ∀ x, (C.code x).Binary (storedScale_le C.key x) ha j (E x) :=
  ⟨maskWidth_le p ha,fun x => (h x).binary _ ha⟩

end PathPrinting.Forest
