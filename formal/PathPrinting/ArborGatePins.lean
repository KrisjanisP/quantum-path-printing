module

public import PathPrinting.ArborGateRipple

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest.Screen

variable {r : ℕ} {I J K : Type}

abbrev SkipRail (r : ℕ) := Rail (r+1) ⊕ Rail (r+1)

def skipBank (r : ℕ) : SkipStore r ≃ Bits (SkipRail r) := join (rail _) (rail _)

def skipGate : Skip r → Gate (Fin r) (SkipRail r)
  | .lower g => (wide g).mount (left _ _ _)
  | .upper g => (wide g).mount (right _ _ _)

theorem skip_act (x : Fin (2^r)) (g : Skip r) (z : SkipStore r) :
    (skipGate g).act (binaryWord x) (skipBank r z) = skipBank r (g.act x z) := by
  obtain ⟨a,b⟩ := z
  cases g with
  | lower g =>
    exact ((left_fits (binaryWord x) (rail _ b)).act (wide g) (rail _ a)).trans
      (congrArg (fun w => glue w (rail _ b)) (wide_act x g a))
  | upper g =>
    exact ((right_fits (binaryWord x) (rail _ a)).act (wide g) (rail _ b)).trans
      (congrArg (glue (rail _ a)) (wide_act x g b))

def rowPlace (I J : Type) (k : K) : Place I J I (K × J) :=
  ⟨fun j => (k,j),fun _ _ h => congrArg Prod.snd h,.input,by intros; simp⟩

theorem rowPlace_fits [DecidableEq K] (x : Bits I) (k : K) (z : K → Bits J) :
    (rowPlace I J k).Fits x x (fun y a => Function.update z k y a.1 a.2) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro y j; simp [rowPlace]
  · rintro y y' ⟨i,j⟩ h
    have hi : i ≠ k := fun he => h j (by rw [he]; rfl)
    simp only [Function.update_of_ne hi]

abbrev PinRail (r : ℕ) := Fin 2 × SkipRail r

def pinBank (r : ℕ) : PinPhase.Bank r ≃ Bits (PinRail r) := rows _ (skipBank r)

def pinGate (g : PinPhase.Gate r) : Gate (Fin r) (PinRail r) :=
  (skipGate g.2).mount (rowPlace _ _ g.1)

theorem binary_index (x : Word r) : binaryWord (indexBits r x) = x := by
  funext i
  exact (indexBits_symm_testBit r (indexBits r x) i).symm.trans
    (congrFun ((indexBits r).symm_apply_apply x) i)

theorem pin_act (x : Word r) (g : PinPhase.Gate r) (z : PinPhase.Bank r) :
    (pinGate g).act x (pinBank r z) = pinBank r (PinPhase.Gate.act x g z) := by
  let v := fun i => skipBank r (z i)
  have e : (fun a : PinRail r => Function.update v g.1 (v g.1) a.1 a.2) = pinBank r z := by
    rw [Function.update_eq_self]; rfl
  have h := (rowPlace_fits x g.1 v).act (skipGate g.2) (v g.1)
  rw [e] at h
  refine h.trans ?_
  have h' := skip_act (indexBits r x) g.2 (z g.1)
  rw [binary_index] at h'
  funext ⟨i,j⟩
  change Function.update v g.1 ((skipGate g.2).act x (skipBank r (z g.1))) i j =
    skipBank r (Function.update z g.1 (g.2.act (indexBits r x) (z g.1)) i) j
  rw [h']
  by_cases hi : i = g.1
  · subst i; simp
  · simp [hi,v]

def pinFlag (r : ℕ) : Probe (Fin r) (PinRail r) where
  tap := ![.work (0,.inl (.inr ())),.work (0,.inr (.inr ())),
    .work (1,.inl (.inr ())),.work (1,.inr (.inr ())),.low]
  table y := !(y 0 || !y 1) || !(y 2 || !y 3)

def pinCircuit (s : Fin 2 → Option (Fin (2^r))) :
    Circuit (Halo.pins s) id (pinBank r) where
  gate := pinGate
  flag := pinFlag r
  acts := pin_act
  reads _ _ := rfl

theorem pin_length (s : Fin 2 → Option (Fin (2^r))) :
    (pinCircuit s).code.length ≤ 16*r+25 := by
  rw [Circuit.length,Halo.Test.cost_eq]
  have := PinPhase.program_length s
  simp only [Halo.pins]
  omega

end PathPrinting.Physical.LocalBit
