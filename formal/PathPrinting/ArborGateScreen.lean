module

public import PathPrinting.ArborGateGuard

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 8192

private theorem compileActions {I J K T : Type} {d r l : ℕ} [DecidableEq K]
    (e : Attached (I × J) (Word d) r l d ≃ Bits K)
    (code : List T) (gate : T → Gate Unit K)
    (f : Word d → Replies r l → T → J → J) (hf : ∀ x ys g, Function.Involutive (f x ys g))
    (works : ∀ g b (z : Attached (I × J) (Word d) r l d),
      (gate g).act (single b) (e z) = e (z.1,z.2.1,f z.1.1.1 z.1.2 g z.2.2)) :
    Deck.script e (Deck.bits (code.map gate)) = Ingress.actions I f hf code := by
  unfold Ingress.actions
  exact Deck.compile e code gate _ works

variable {A M T Z : Type} {N n a T₀ p r l : ℕ}
  {h : n ≤ 2^Nat.clog 2 N} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout (Nat.clog 2 N) B} {C : Chip h B T Z} {L : Ingress.Leads P C}
  [DecidableEq M]

/-- Decode the raw replies, then execute the guard on the parser and chip endpoints. -/
def Harness.analysisCode (H : Harness L M) (hu : 0 < Nat.clog 2 N)
    (f : Forest.CutFields N (a+5) T₀) (q : ℕ) :
    List (Gate Unit (Rack M (GuardRail N a) (Nat.clog 2 N) p q (Nat.clog 2 N+1+(p+q)) r l)) :=
  let d := Nat.clog 2 N+1+(p+q)
  C.code.map (H.chipGate (GuardRail N a) q d) ++
    (guardCode hu f).map (fun g => g.mount (guardPlace H.pin))

theorem Harness.analysis_script (H : Harness L M) (hu : 0 < Nat.clog 2 N)
    (f : Forest.CutFields N (a+5) T₀) (q : ℕ) :
    Deck.script (rack (Nat.clog 2 N) p q (Nat.clog 2 N+1+(p+q)) r l H.bank (guardBank N a))
      (Deck.bits (H.analysisCode hu f q)) = L.analyze (Forest.Screen.guard hu f) q := by
  let d := Nat.clog 2 N+1+(p+q)
  let e := rack (Nat.clog 2 N) p q d r l H.bank (guardBank N a)
  let F := Forest.Screen.guard hu f
  simp only [Harness.analysisCode, guardCode, Deck.bits, List.map_append, List.map_map]
  rw [Deck.append, Ingress.Leads.analyze]
  refine congrArg₂ List.append ?_ ?_
  · simpa only [e, d, Deck.bits, List.map_map] using
      compileActions e C.code (H.chipGate (GuardRail N a) q d)
        (fun _ ys g => L.readGate q (Forest.Screen.Store N a) g ys)
        (fun _ ys g => L.readGate_inv q (Forest.Screen.Store N a) g ys)
        (H.chip_act (guardBank N a) q)
  · simpa only [e, d, F, Deck.bits, List.map_map, Function.comp_def, Harness.screenGate] using
      compileActions e F.gates (H.screenGate q d)
        (fun _ _ => Ingress.assess C F q) (fun _ _ => Ingress.assess_inv F q) H.screen_act

end PathPrinting.Physical.LocalBit
