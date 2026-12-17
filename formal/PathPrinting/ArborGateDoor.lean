module

public import PathPrinting.ArborGateMirror

@[expose] public section
namespace PathPrinting.Physical.LocalBit

variable {n u p q d : ℕ}

def validJoin : Gate (Fin 3) Unit where
  dst := ()
  probe := ⟨![.input 0,.input 1,.input 2,.low,.low],fun z => z 0 && (z 1 || z 2)⟩
  safe k := by fin_cases k <;> intro he <;> cases he

def validWord (n p q : ℕ) (x : Word (u+1+(p+q))) :=
  let z := Ingress.fields u p q x
  let a := (rangeCircuit u n).signal z.vertex
  let b := (rangeCircuit (p+q) (2^p)).signal z.slot
  validJoin.act ![a,z.aux,b] (single false) ()

theorem validWord_eq (n p q : ℕ) (x : Word (u+1+(p+q))) :
    let z := Halo.room u p q x
    validWord n p q x = ((Halo.below u n).bit z.1 &&
      (z.2.1 || (Halo.below (p+q) (2^p)).bit z.2.2)) := by
  dsimp only [validWord]
  rw [rangeSignal_eq,rangeSignal_eq]
  unfold Gate.act
  rw [Function.update_self,show single false validJoin.dst = false by rfl,Bool.false_xor]
  rfl

def readVertex (h : n ≤ 2^u) (p q : ℕ) (x : Word (u+1+(p+q))) : Option (Fin n) :=
  if ok : validWord n p q x then
    some ⟨(Ingress.fields u p q x).vertex.val,by
      rw [validWord_eq] at ok
      have hv := (Bool.and_eq_true_iff.mp ok).1
      rw [Halo.below_bit h] at hv
      exact of_decide_eq_true hv⟩
  else none

theorem readVertex_eq (h : n ≤ 2^u) (p q : ℕ) (x : Word (u+1+(p+q))) :
    readVertex h p q x = Halo.endpoints.vertex h p q x := by
  simp only [readVertex,validWord_eq,Halo.endpoints.vertex]
  rfl

/-- The measured source and destination supply the two vertex fields.
The branch bit and both range checks decide whether each field is usable. -/
def readPair (h : n ≤ 2^u) (p : ℕ) :
    {d : ℕ} → Panel n u p d → Word d → Word d → Option (Sym2 (Fin n))
  | _, .idle, _, _ => none
  | _, .live q _, x, y =>
    let same := (zeroCircuit _).signal (indexBits _ (difference x y))
    let a := readVertex h p q x
    let b := readVertex h p q y
    if same then none else do
      let v ← a
      let w ← b
      return s(v,w)

theorem readPair_eq (h : n ≤ 2^u) (p : ℕ) (J : Panel n u p d) :
    readPair h p J = Halo.endpoints h p J := by
  cases J with
  | idle => rfl
  | live q b =>
    funext x y
    simp only [readPair,difference_eq,zeroSignal_eq,readVertex_eq,Halo.endpoints]

/-- The slack of eight entries in `endpointCost` is reserved for flag
handling. There is no work on an idle panel. -/
def readPrice (n u p : ℕ) : {d : ℕ} → Panel n u p d → ℕ
  | _, .idle => 0
  | _, .live q _ =>
    let d := u+1+(p+q)
    (differenceCode d).length + (zeroCircuit d).code.length +
      2*((rangeCircuit u n).code.length + (rangeCircuit (p+q) (2^p)).code.length + 1)

def readReserve (n u p : ℕ) (J : Panel n u p d) :=
  readPrice n u p J + (match J with | .idle => 0 | .live _ _ => 8)

theorem readReserve_eq (n u p : ℕ) (J : Panel n u p d) :
    readReserve n u p J = Halo.endpointCost n u p J := by
  cases J with
  | idle => rfl
  | live q b =>
    simp only [readReserve,readPrice,differenceCode_length,Circuit.length,Halo.endpointCost]
    omega

end PathPrinting.Physical.LocalBit
