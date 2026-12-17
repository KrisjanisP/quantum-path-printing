module

public import PathPrinting.TriadTurn
public import PathPrinting.NumberedRead

@[expose] public section
namespace PathPrinting.Forest.Screen
open Blocks.Triad Physical

variable {L : ℕ} {X R G : Type}

abbrev ArrayStore (R : Type) (L : ℕ) := R × Word L × Hear L

def readyArray (z : R) (L : ℕ) : ArrayStore R L := (z,zero _,quiet false)

inductive Stage (G : Type) (L : ℕ)
  | one (i : Fin L) (g : G)
  | gather (g : Ripple.Gate L)

def Stage.act (f : X → G → R × Bool → R × Bool) (x : X) :
    Stage G L → ArrayStore R L → ArrayStore R L
  | .one i g, (r,w,b) =>
    let v := f x g (r,w i)
    (v.1,Function.update w i v.2,b)
  | .gather g, (r,w,b) => (r,w,listen (indexBits L w) g b)

theorem Stage.inv (f : X → G → R × Bool → R × Bool)
    (hf : ∀ x g, Function.Involutive (f x g)) (x : X) (g : Stage G L) :
    Function.Involutive (Stage.act f x g) := by
  rintro ⟨r,w,b⟩
  cases g with
  | one i g =>
    simp only [act,Function.update_self,Function.update_idem,Prod.mk.eta,hf x g (r,w i),
      Function.update_eq_self]
  | gather g => exact congrArg (fun a => (r,w,a)) (listen_inv _ g b)

/-- Run each row against its own flag, then OR the flags into the output bit. -/
def array (p : Fin L → List G) : List (Stage G L) :=
  (List.finRange L).flatMap (fun i => (p i).map (Stage.one i)) ++
    (Ripple.program L Ripple.nonzero).map Stage.gather

private theorem one_run (f : X → G → R × Bool → R × Bool) (x : X)
    (p : List G) (i : Fin L) (r : R) (w : Word L) (b : Hear L) :
    sweep (Stage.act f) x (p.map (Stage.one i)) (r,w,b) =
      let v := sweep f x p (r,w i)
      (v.1,Function.update w i v.2,b) := by
  let e (v : R × Bool) : ArrayStore R L := (v.1,Function.update w i v.2,b)
  have he : e (r,w i) = (r,w,b) := by simp [e]
  rw [← he]
  exact sweep_map (Stage.act f) x (Stage.one i) (f x) e
    (by intro g v; simp [Stage.act,e,Prod.mk.eta]) p (r,w i)

private theorem rows_run (f : X → G → R × Bool → R × Bool) (p : Fin L → List G)
    (x : X) (z : R) (test : Fin L → Bool)
    (h : ∀ i b, sweep f x (p i) (z,b) = (z,b ^^ test i))
    (is : List (Fin L)) (hn : is.Nodup) (w : Word L) (b : Hear L) :
    sweep (Stage.act f) x (is.flatMap (fun i => (p i).map (Stage.one i))) (z,w,b) =
      (z,fun i => if i ∈ is then w i ^^ test i else w i,b) := by
  induction is generalizing w with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,sweep_append,one_run,h]
    dsimp only
    rw [ih hs]
    congr 2
    funext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

private theorem gather_run (f : X → G → R × Bool → R × Bool) (x : X) (z : R)
    (w : Word L) :
    sweep (Stage.act f) x ((Ripple.program L Ripple.nonzero).map Stage.gather)
      (z,w,quiet false) = (z,w,quiet (decide (indexBits L w ≠ 0))) := by
  have hr : sweep listen (indexBits L w) (Ripple.program L Ripple.nonzero) (quiet false) =
      quiet (decide (indexBits L w ≠ 0)) := by
    rw [listen_run]
    change (Ripple.Code.run _ (Ripple.blank _ false)).2 = _
    rw [Ripple.nonzero_run,Bool.false_xor]
    rfl
  exact (sweep_map (Stage.act f) x Stage.gather (listen (indexBits L w))
    (fun b => (z,w,b)) (fun _ _ => rfl) _ (quiet false)).trans
      (congrArg (fun b => (z,w,b)) hr)

theorem array_run (f : X → G → R × Bool → R × Bool) (p : Fin L → List G) (x : X)
    (z : R) (test : Fin L → Bool)
    (h : ∀ i b, sweep f x (p i) (z,b) = (z,b ^^ test i)) :
    (sweep (Stage.act f) x (array p) (readyArray z L)).2.2.2 = (List.finRange L).any test := by
  have hw : (fun i : Fin L => if i ∈ List.finRange L then zero L i ^^ test i else zero L i) =
      test := by
    funext i
    simp [zero,List.mem_finRange]
  rw [array,readyArray,sweep_append,rows_run f p x z test h _ (List.nodup_finRange L),hw,
    gather_run]
  change decide (indexBits L test ≠ 0) = (List.finRange L).any test
  have hz : indexBits L test = 0 ↔ ∀ i, test i = false := by
    have hzero (i : Fin L) : (indexBits L).symm 0 i = false := by
      rw [indexBits_symm_testBit]
      change (0 : ℕ).testBit i.val = false
      simp
    constructor
    · intro he i
      rw [← (indexBits L).symm_apply_apply test,he,hzero]
    · intro he
      apply (indexBits L).symm.injective
      rw [Equiv.symm_apply_apply]
      funext i
      rw [he,hzero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.any_eq_true,List.mem_finRange,true_and,ne_eq,hz,
    not_forall,Bool.not_eq_false]

theorem array_length (p : Fin L → List G) (k : ℕ) (h : ∀ i, (p i).length = k) :
    (array p).length = L*k+(2*L+1) := by
  have hr (is : List (Fin L)) :
      (is.flatMap (fun i => (p i).map (Stage.one i))).length = is.length*k := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp [List.flatMap_cons,h,ih,Nat.succ_mul,Nat.add_comm]
  simp only [array,List.length_append,hr,List.length_finRange,List.length_map,
    Ripple.program_length]

theorem card_array (R : Type) [Fintype R] (L : ℕ) :
    Fintype.card (ArrayStore R L) = Fintype.card R * 2^(2*L+2) := by
  simp only [ArrayStore,Hear,SeedWalk.Ladder.Bank,Word,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]
  rw [← pow_succ,← pow_add,show L+(L+1+1) = 2*L+2 by omega]

end PathPrinting.Forest.Screen
