module

public import PathPrinting.ArborScreen

@[expose] public section
namespace PathPrinting.Forest.Beacon

structure Plan (r : ℕ) where
  seed : Hash.Seed r
  shift : ℕ
  high : Fin (2^r+1)
  low : Fin (2^r+1)
  avoid : Option (Fin (2^r))
  bound : Fin (2^r+1)
  combine : Bool → Bool → Bool → Bool → Bool

def Plan.test {r : ℕ} (p : Plan r) (w : ℕ) (x : Fin (2^r)) (v : Hash.Bits r) :=
  p.combine (Hash.below p.seed v p.shift w p.high)
    (Hash.below p.seed v p.shift w p.low)
    (decide (some x ≠ p.avoid)) (decide (x.val < p.bound.val))

def extend (n : ℕ) (x : IdWord n) : Fin (2^Direction.width n) :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) (by unfold Direction.width; omega)) x

def plan (n : ℕ) (f : TagFields n) : Plan (Direction.width n) :=
  match f with
  | (none, none) => ⟨(0,0),0,0,0,none,0,fun _ _ _ _ => false⟩
  | (some x, none) => ⟨(0,0),0,0,0,some (extend n x),0,fun _ _ diff _ => !diff⟩
  | (_, some (s,j,limit,none)) => ⟨s,j,limit,0,none,0,fun hi _ _ _ => hi⟩
  | (_, some (s,j,limit,some (k,avoid))) =>
    ⟨s,j,k.succ,k.castSucc,avoid,limit,fun hi lo diff lt => hi && !lo && (diff && lt)⟩

theorem plan_test (n : ℕ) (f : TagFields n) (w : ℕ) (x : IdWord n) :
    (plan n f).test w (extend n x) (vertexInput n x) = TagFields.scan n f w x := by
  rcases f with ⟨v,_ | ⟨s,j,limit,_ | ⟨k,avoid⟩⟩⟩
  · cases v with
    | none => rfl
    | some y =>
      have h : extend n x = extend n y ↔ x = y := by
        constructor <;> intro he
        · exact Fin.ext (congrArg (fun z : Fin (2^Direction.width n) => z.val) he)
        · exact congrArg (extend n) he
      simp [plan,Plan.test,TagFields.scan,h]
  · simp only [plan,Plan.test,TagFields.scan]
  · have h : some (extend n x) ≠ avoid ↔ some x.val ≠ avoid.map Fin.val := by
      cases avoid <;> simp [Fin.ext_iff,extend]
    apply Bool.eq_iff_iff.mpr
    simp only [plan,Plan.test,TagFields.scan,Hash.matchesBucket,Bool.and_eq_true,
      decide_eq_true_eq,h]
    tauto

theorem vertex_bit (n : ℕ) (x : IdWord n) (i : Fin (Direction.width n)) :
    decide (vertexInput n x i ≠ 0) = x.val.testBit i.val := by
  rw [← Hash.numeral_testBit]
  change (ranks _ (vertexInput n x)).val.testBit i.val = _
  rw [vertexInput,padNumber_rank]

end PathPrinting.Forest.Beacon
