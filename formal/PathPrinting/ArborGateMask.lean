module

public import PathPrinting.ArborGateMux
public import PathPrinting.ArborGateOrient
public import PathPrinting.ArborScreenBounds

@[expose] public section
namespace PathPrinting.Physical.LocalBit
open Forest Blocks.Triad

set_option synthInstance.maxSize 512

abbrev PollRail (n a : ℕ) := ArrayRail (hashBits n) (listSize n (a+5))
abbrev GuardRail (n a : ℕ) :=
  Rail (Nat.clog 2 n) ⊕ PollRail n a ⊕ SkipRail (2*Nat.clog 2 n)

def guardBank (n a : ℕ) : Screen.Store n a ≃ Bits (GuardRail n a) :=
  join (rail _) (join (arrayBank _ _) (skipBank _))

variable {n a T : ℕ}
local notation "u" => Nat.clog 2 n

def ballotSide (g : Screen.Ballot n a) (b : Bool) : Gate (Ends u) (GuardRail n a) :=
  (((arrayGate g).mount (feed _ fun j => endSrc u b j.val)).mount
    (left _ _ _)).mount (right _ _ _)

def omitSide (a : ℕ) (g : Screen.Skip (2*u)) (b : Bool) : Gate (Ends u) (GuardRail n a) :=
  (((skipGate g).mount (feed _ fun j => endSrc u b j.val)).mount
    (right _ _ _)).mount (right _ _ _)

def guardGate : Screen.Gate n a → Gate (Ends u) (GuardRail n a)
  | .order g => (orderGate g).mount (left _ _ _)
  | .cast g => mux (.work (.inl (.inr ()))) (ballotSide g) (fun _ => rfl) (by
      intro h; exact Sum.inl_ne_inr (Source.work.inj h))
  | .except g => mux (.work (.inl (.inr ()))) (omitSide (n := n) a g) (fun _ => rfl) (by
      intro h; exact Sum.inl_ne_inr (Source.work.inj h))

theorem guard_act (v : Names u) (g : Screen.Gate n a) (z : Screen.Store n a) :
    (guardGate g).act (ends v) (guardBank n a z) = guardBank n a (g.act v z) := by
  obtain ⟨b,c,t⟩ := z
  let x := ends v
  let B := rail _ b
  let C := arrayBank _ _ c
  let D := skipBank _ t
  let y := Screen.pair n (side v b.2)
  cases g with
  | order g =>
    exact ((left_fits x (glue C D)).act (orderGate g) B).trans
      (congrArg (fun w => glue w (glue C D)) (order_act v g b))
  | cast g =>
    have h := (feed_fits (J := PollRail n a) _ _ _ (edge_src n v b.2)).act (arrayGate g) C
    let m := (arrayGate g).mount (feed _ fun j => endSrc u b.2 j.val)
    have he := h.trans (array_act (edgeInput n y) g c)
    have hc := ((left_fits x D).act m C).trans (congrArg (fun w => glue w D) he)
    have dual : ∀ s, (ballotSide g s).Dual :=
      fun _ => (((array_dual g).mount _).mount _).mount _
    refine (mux_act x (guardBank n a (b,c,t)) (.work (.inl (.inr ()))) (ballotSide g)
      (fun _ => rfl) (by intro h; exact Sum.inl_ne_inr (Source.work.inj h)) dual).trans ?_
    exact ((right_fits x B).act (m.mount (left _ _ _)) (glue C D)).trans (congrArg (glue B) hc)
  | except g =>
    have h := (feed_fits (J := SkipRail (2*u)) _ _ _ (pair_src n v b.2)).act (skipGate g) D
    let m := (skipGate g).mount (feed _ fun j => endSrc u b.2 j.val)
    have he := h.trans (skip_act y g t)
    have ht := ((right_fits x C).act m D).trans (congrArg (glue C) he)
    have dual : ∀ s, (omitSide (n := n) a g s).Dual :=
      fun _ => (((skip_dual g).mount _).mount _).mount _
    refine (mux_act x (guardBank n a (b,c,t)) (.work (.inl (.inr ()))) (omitSide (n := n) a g)
      (fun _ => rfl) (by intro h; exact Sum.inl_ne_inr (Source.work.inj h)) dual).trans ?_
    exact ((right_fits x B).act (m.mount (right _ _ _)) (glue C D)).trans (congrArg (glue B) ht)

def verdictProbe (n a : ℕ) : Probe (Ends u) (GuardRail n a) where
  tap := ![.work (.inr (.inl (.inr (.inr (.inr ()))))),
    .work (.inr (.inr (.inl (.inr ())))),.work (.inr (.inr (.inr (.inr ())))),.low,.low]
  table y := !y 0 && (y 1 || !y 2)

theorem verdict_value (x : Bits (Ends u)) (z : Screen.Store n a) :
    (verdictProbe n a).value x (guardBank n a z) = Screen.verdict z := rfl

def guardCode (hu : 0 < u) (f : CutFields n (a+5) T) :=
  (Screen.guard hu f).gates.map guardGate

theorem guard_run (hu : 0 < u) (f : CutFields n (a+5) T) (v : Names u)
    (z : Screen.Store n a) :
    run (ends v) (guardCode hu f) (guardBank n a z) =
      guardBank n a (Blocks.Triad.sweep Screen.Gate.act v (Screen.guard hu f).gates z) :=
  sweep_map Gate.act (ends v) guardGate (Screen.Gate.act v) (guardBank n a)
    (guard_act v) _ z

theorem guard_verdict (hu : 0 < u) (f : CutFields n (a+5) T) (x y : IdWord n) :
    (verdictProbe n a).value (ends (x,y))
      (run (ends (x,y)) (guardCode hu f) (guardBank n a (Screen.start n a))) =
        CutFields.scan hu f x y := by
  rw [guard_run,verdict_value]
  exact Screen.guard_run hu f x y

theorem guard_length (ha : a+22 ≤ u) (hu : 0 < u) (f : CutFields n (a+5) T) :
    (guardCode hu f).length ≤ 120*(a+22)*u^3 := by
  rw [guardCode,List.length_map]
  exact Screen.guard_length ha hu f

end PathPrinting.Physical.LocalBit
