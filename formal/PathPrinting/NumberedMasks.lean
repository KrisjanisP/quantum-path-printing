module

public import PathPrinting.PhysicalFilters
public import PathPrinting.RankReturn

@[expose] public section
namespace PathPrinting.Forest

open SeedWalk Hash

abbrev IdWord (n : ℕ) := Fin (2^Nat.clog 2 n)
abbrev PairWord (n : ℕ) := Fin (2^(2*Nat.clog 2 n))

abbrev CutFields (n a T : ℕ) :=
  let j := baseLog n
  Option (Coins (halfSeed n) (spacing (2^j)) (listSize n a) ×
    (Fin (listSize n a) → Fin ((startLog n a T+j-1)/j+1)) × Option (PairWord n))

abbrev TagFields (n : ℕ) := TargetData (IdWord n) (Direction.width n)
abbrev MaskFields (n a T : ℕ) := CutFields n a T × TagFields n

variable {n a T : ℕ}

def sortedId (n : ℕ) (x y : IdWord n) : PairWord n :=
  pairNumber (Function.Embedding.refl _) _ le_rfl s(x,y)

def edgeInput (n : ℕ) (p : PairWord n) : Bits (hashBits n) :=
  padNumber _ (by unfold hashBits; omega) p

def vertexInput (n : ℕ) (x : IdWord n) : Bits (Direction.width n) :=
  padNumber _ (by unfold Direction.width; omega) x

def hashValue {r : ℕ} (s : Seed r) (x : Bits r) :=
  (numeral r (Hash.hash s x)).val

/-- Only the size parameters, retained fields and two binary IDs are
arguments. In particular there is no vertex type or embedding argument. -/
def CutFields.keep (hu : 0 < Nat.clog 2 n) (b : CutFields n a T) (x y : IdWord n) : Bool :=
  match b with
  | none => true
  | some (w,L,skip) =>
    let e := (tapeLayouts n hu).1
    let p := sortedId n x y
    !(List.finRange (listSize n a)).any (fun k =>
      decide (hashValue (seeds e w k) (edgeInput n p) <
        2^hashBits n / scale (startLog n a T) (baseLog n) (L k))) &&
          decide (some p ≠ skip)

def TagFields.mark (n : ℕ) (b : TagFields n) (cap : ℕ) (x : IdWord n) : Bool :=
  match b with
  | (none, none) => false
  | (some v, none) => decide (x = v)
  | (_, some (s,j,limit,mode)) =>
    let k := hashValue s (vertexInput n x) / (2^j.val * cap)
    match mode with
    | none => decide (k < limit.val)
    | some (bucket,avoid) =>
      decide (k = bucket.val ∧ some x.val ≠ avoid.map Fin.val ∧ x.val < limit.val)

noncomputable section
variable {V : Type} [Fintype V]

def pairId (V : Type) [Fintype V] : Sym2 V ↪ PairWord (Fintype.card V) :=
  pairNumber (vertexNumber V) _ le_rfl

theorem sortedId_eq (x y : V) :
    sortedId (Fintype.card V) (vertexNumber V x) (vertexNumber V y) = pairId V s(x,y) := rfl

theorem edgeInput_eq (z : Sym2 V) :
    edgeInput (Fintype.card V) (pairId V z) =
      edgeLabels V (hashBits (Fintype.card V)) (by unfold hashBits; omega) z := by
  apply (ranks _).injective
  apply Fin.ext
  refine Sym2.inductionOn z fun x y => ?_
  rw [edgeLabels_rank,edgeInput,padNumber_rank]
  rfl

def FilterData.numbered (d : FilterData V a T) : CutFields (Fintype.card V) a T :=
  d.map fun z => (z.1,z.2.1,z.2.2.map (pairId V))

def TargetData.numbered (d : TargetData V (Direction.width (Fintype.card V))) :
    TagFields (Fintype.card V) :=
  (d.1.map (vertexNumber V),d.2)

theorem FilterData.numbered_eq (hu : 0 < Nat.clog 2 (Fintype.card V)) (d : FilterData V a T)
    (x y : V) :
    CutFields.keep hu d.numbered (vertexNumber V x) (vertexNumber V y) = accept hu d x y := by
  classical
  rcases d with _ | ⟨w,L,b⟩
  · rfl
  have he : (some (pairId V s(x,y)) ≠ b.map (pairId V)) ↔ some s(x,y) ≠ b := by
    cases b <;> simp [(pairId V).injective.eq_iff]
  simp only [numbered,Option.map_some,CutFields.keep,accept,sortedId_eq,edgeInput_eq,he]
  rfl

theorem TargetData.numbered_eq (d : TargetData V (Direction.width (Fintype.card V)))
    (c : V → ℕ) (x : V) :
    TagFields.mark (Fintype.card V) d.numbered (c x) (vertexNumber V x) =
      test c (vertexLabels V) d x := by
  classical
  rcases d with ⟨_ | v,_ | ⟨s,j,k,_ | ⟨b,t⟩⟩⟩
  · rfl
  · rfl
  · cases t <;> simp [numbered,TagFields.mark,test,TargetMenu.test,bucketAt,hashValue,
      vertexInput,vertexLabels,byRank,Fin.ext_iff,ranks,padNumber]
  · simp [numbered,TagFields.mark,test,TargetMenu.test,(vertexNumber V).injective.eq_iff]
  · rfl
  · cases t <;> simp [numbered,TagFields.mark,test,TargetMenu.test,bucketAt,hashValue,
      vertexInput,vertexLabels,byRank,Fin.ext_iff,ranks,padNumber]

end
end PathPrinting.Forest
