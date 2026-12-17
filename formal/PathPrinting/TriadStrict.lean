module

public import PathPrinting.TriadLess
public import PathPrinting.TriadScan

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin

variable {k h d n l a m w : ℕ}

abbrev Panel (k h d : ℕ) := Front k h d × Front k h d × Hear (h+h)
def clear : Panel k h d := (dark,dark,quiet false)

inductive Chip (k h d : ℕ)
  | left (g : Probe k h d)
  | right (g : Probe k h d)
  | below (a : ℕ) (g : Ripple.Gate (h+h))

def Chip.act (v : Names h) : Chip k h d → Panel k h d → Panel k h d
  | .left g, (x,y,t) => (g.act v x,y,t)
  | .right g, (x,y,t) => (x,g.act v y,t)
  | .below a g, (x,y,t) => (x,y,listen (joinName a v) g t)

theorem Chip.inv (v : Names h) (g : Chip k h d) : Function.Involutive (g.act v) := by
  rintro ⟨x,y,t⟩
  cases g with
  | left g => exact congrArg (fun z => (z,y,t)) (Probe.inv v g x)
  | right g => exact congrArg (fun z => (x,z,t)) (Probe.inv v g y)
  | below a g => exact congrArg (fun z => (x,y,z)) (listen_inv _ g t)

/-- Two counts and a comparison, followed later by reversal. A tie
at the all-false sentinel must still compare the two names. -/
def inspect (p : Layers k h d l) (a q : ℕ) : List (Chip k h d) :=
  (earlier p (boundary a q)).map Chip.left ++
  (earlier p (boundary a q+1)).map Chip.right ++
  (Ripple.program (h+h) (Ripple.borrow (lastName a q))).map (Chip.below a)

def result (s : Panel k h d) := s.1.2.2 || (s.2.1.2.2 && s.2.2.2)

theorem inspect_run (v : Names h) (p : Layers k h d l) (ha : a ≤ h) (q : ℕ) :
    sweep Chip.act v (inspect p a q) clear =
      (sweep Probe.act v (earlier p (boundary a q)) dark,
       sweep Probe.act v (earlier p (boundary a q+1)) dark,
       quiet (decide ((joinName a v).val < lastName a q))) := by
  have hl (f : List (Probe k h d)) :
      sweep Chip.act v (f.map Chip.left) clear =
        (sweep Probe.act v f dark,dark,quiet false) :=
    sweep_map Chip.act v Chip.left (Probe.act v) (fun x => (x,dark,quiet false))
      (fun _ _ => rfl) f dark
  have hr (f : List (Probe k h d)) (x : Front k h d) :
      sweep Chip.act v (f.map Chip.right) (x,dark,quiet false) =
        (x,sweep Probe.act v f dark,quiet false) :=
    sweep_map Chip.act v Chip.right (Probe.act v) (fun y => (x,y,quiet false))
      (fun _ _ => rfl) f dark
  have ht (f : Ripple.Code (h+h)) (x y : Front k h d) :
      sweep Chip.act v (f.map (Chip.below a)) (x,y,quiet false) =
        (x,y,sweep listen (joinName a v) f (quiet false)) :=
    sweep_map Chip.act v (Chip.below a) (listen (joinName a v)) (fun t => (x,y,t))
      (fun _ _ => rfl) f (quiet false)
  have he : lastName a q < 2^(h+h) :=
    (Nat.mod_lt _ (Nat.two_pow_pos (a+a))).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add ha ha))
  rw [inspect,sweep_append,sweep_append,hl,hr,ht,listen_run]
  exact congrArg (fun t => (_,_,t)) (congrArg Prod.snd (Ripple.compare_run he (joinName a v) false)
    |>.trans (by rw [Bool.false_xor]; rfl))

theorem inspect_result {Ω : Type} (b : Ω → Sym2 (Fin n) → Bool) (z : Fin l → Ω)
    (hl : l < 2^m) (ha : a ≤ h) (hn : n ≤ 2^a) (hn' : n ≤ 2^h) (hs : l < 2^h)
    (p : Layers k h d l) (u : Sym2 (Fin n))
    (hp : ∀ j, execute (p j) (taps (edgeName hn' u)) (0,0,0,0,0,0) =
      (0,0,0,0,0,digit (b (z j) u))) (q : ℕ) :
    result (sweep Chip.act (edgeName hn' u) (inspect p a q) clear) =
      decide ((deck b m a z).key u < q) := by
  rw [inspect_run _ _ ha,result,earlier_run b z u _ p hp hs,earlier_run b z u _ p hp hs]
  simp only [quiet,deck_lt b z hl ha hn hn' u q,Bool.decide_or,Bool.decide_and]

def panelCost (l h w : ℕ) := 2*(l*(2*w+3*h)+(2*h+1))+(2*(h+h)+1)

theorem inspect_length (p : Layers k h d l) (hp : ∀ j, (p j).length ≤ w) (a q : ℕ) :
    (inspect p a q).length ≤ panelCost l h w := by
  simp only [inspect,List.length_append,List.length_map,Ripple.program_length,panelCost]
  rw [two_mul (l*_+_)]
  exact Nat.add_le_add_right (Nat.add_le_add (earlier_length p hp _) (earlier_length p hp _)) _

end PathPrinting.Blocks.Triad
