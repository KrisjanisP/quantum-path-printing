module

public import PathPrinting.FirstInvoice
public import PathPrinting.Encoding
public import PathPrinting.ScaleTable

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Search

/-- Table dimensions, without an enumeration of vertices, pairs, tags
or hypothetical reports. `q` is the reciprocal failure allowance. -/
def terminalCount (I K q : ℕ) := trialCount (I * ((K+1)*2)) q

def labelCount (I K r q : ℕ) := trialCount (I * ((K+1)*2 + (K+1)*(2^r+1))) q

def tagCount (L K r q : ℕ) :=
  labelCount (L * (1+(2^r+2^r*2^r))) K r q

def splits (n : ℕ) := 7*(Nat.log 2 n+1)

def freshCount (n K b q : ℕ) :=
  drawCount (splits n * ((K+1)*((b+2)*(n*n)))) q

def edgeCount (n K b q : ℕ) :=
  let k := freshCount n K b q
  let phases := splits n * (3+k)+1
  trialCount (phases * ((K+1)*(2 + (n^2 + 1 + 2*(b+2))*n^2))) q

theorem terminal_count (I : Type) [Fintype I] (K n a : ℕ) :
    terminalCount (Fintype.card I) K (n^a) = Terminal.trials I K (1/(n:ℝ)^a) := by
  rw [Terminal.trials,← Nat.cast_pow,trialsFor_inv]
  simp only [terminalCount,Schedule.Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

omit [Fintype V] in
theorem label_count (I : Type) [Fintype I] (r n a : ℕ) :
    labelCount (Fintype.card I) Q.K r (n^a) = Q.labelTrials I r (1/(n:ℝ)^a) := by
  rw [labelTrials,← Nat.cast_pow,trialsFor_inv]
  simp only [labelCount,LabelSlot,MemberIndex,Schedule.Index,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_sum]

omit [Fintype V] in
theorem tag_count (L r n a : ℕ) :
    tagCount L Q.K r (n^a) = Q.labelTrials (TagId r L) r (1/(n:ℝ)^a) := by
  rw [← label_count]
  simp [tagCount,TagId,Fintype.card_prod,Fintype.card_sum]

theorem fresh_count (a : ℕ) :
    let n := Fintype.card V
    freshCount n Q.K Q.b (n^a) = Q.freshDraws (1/(n:ℝ)^a) := by
  dsimp only
  rw [freshDraws,← Nat.cast_pow,drawsFor_inv]
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp only [Clock,Scale,Fintype.card_fin]
  rfl

theorem edge_count (a : ℕ) :
    let n := Fintype.card V
    edgeCount n Q.K Q.b (n^a) = Q.scanTrials (1/(n:ℝ)^a) := by
  dsimp only
  rw [scanTrials,← fresh_count,← Nat.cast_pow,trialsFor_inv]
  unfold testLimit
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_sum]
  simp only [Fintype.card_fin]
  rfl

end PathPrinting.Forest.Arbor
