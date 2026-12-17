module

public import PathPrinting.BitTape

@[expose] public section
namespace PathPrinting.Bits

variable {S : Type} {w : ℕ}

def truncSum (x y : Word S w) (c : Bool) (p : ℕ) : Word S w :=
  fun s => (((x s + y s + BitVec.setWidth w (.ofBool c)).setWidth p).setWidth w)

theorem Net.carry (hw : 0 < w) (x y : Word S w) (c : Bool) (p : ℕ) (hp : p ≤ w) :
    Net 4 (p+1) [x,y]
      [x,y,truncSum x y c p,flag w (fun s => BitVec.carry p (x s) (y s) c)] := by
  induction p with
  | zero =>
    apply Net.layer (by simp) (by simp)
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons
    · have he : truncSum x y c 0 = fun _ => (0 : BitVec w) := by
        funext s
        apply BitVec.eq_of_getLsbD_eq
        intro i
        simp [truncSum, BitVec.getLsbD_setWidth]
      rw [he]
      exact Emit.const _
    · apply Layer.cons
      · apply Emit.flag
        simpa using (Wire.const (A := [x,y]) c).gate
      · exact Layer.nil
  | succ p ih =>
    have hlt : p < w := by omega
    let a := truncSum x y c p
    let b := flag w (fun s => BitVec.carry p (x s) (y s) c)
    have hstep : Layer [x,y,a,b]
        [x,y,truncSum x y c (p+1),
          flag w (fun s => BitVec.carry (p+1) (x s) (y s) c)] := by
      apply Layer.cons (Emit.copy (by simp))
      apply Layer.cons (Emit.copy (by simp))
      apply Layer.cons
      · intro i hi
        by_cases hip : i < p
        · have h := (Wire.bit (A := [x,y,a,b]) (x := a) (by simp) i).gate
          simpa [a, truncSum, BitVec.getLsbD_setWidth, hi, hip, show i < p+1 by omega] using h
        · by_cases hie : i = p
          · subst i
            have h := Gate.tri (Wire.bit (A := [x,y,a,b]) (x := x) (by simp) p)
              (Wire.bit (A := [x,y,a,b]) (x := y) (by simp) p)
              (Wire.flag hw (A := [x,y,a,b]) (u := fun s => BitVec.carry p (x s) (y s) c) (by simp [b]))
              (fun a b c => a ^^ (b ^^ c))
            convert h using 1
            funext s
            simp only [truncSum, BitVec.getLsbD_setWidth, hlt, show p < p+1 by omega,
              decide_true, Bool.true_and]
            exact BitVec.getLsbD_add_add_bool hlt _ _ _
          · have hge : ¬ i < p+1 := by omega
            simpa [truncSum, BitVec.getLsbD_setWidth, hge] using
              (Wire.const (A := [x,y,a,b]) false).gate
      · apply Layer.cons
        · apply Emit.flag
          have h := Gate.tri (Wire.bit (A := [x,y,a,b]) (x := x) (by simp) p)
            (Wire.bit (A := [x,y,a,b]) (x := y) (by simp) p)
            (Wire.flag hw (A := [x,y,a,b]) (u := fun s => BitVec.carry p (x s) (y s) c) (by simp [b]))
            Bool.atLeastTwo
          simpa [BitVec.carry_succ] using h
        · exact Layer.nil
    have hnet := Net.seq (ih (by omega)) (Net.layer (by simp) (by simp) hstep)
    simpa [a,b, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnet

theorem Net.add (hw : 0 < w) (x y : Word S w) :
    Net 4 (w+2) [x,y] [fun s => x s + y s] := by
  have h := Net.carry hw x y false w (by omega)
  have he : truncSum x y false w = fun s => x s + y s := by
    funext s
    simp [truncSum]
  rw [he] at h
  have h' := Net.seq h (Net.layer (by simp) (by simp)
    (Layer.copy (by simp) : Layer [x,y,fun s => x s + y s,
      flag w (fun s => BitVec.carry w (x s) (y s) false)] [fun s => x s + y s]))
  simpa [Nat.add_assoc] using h'

theorem Net.minus (hw : 0 < w) (x y : Word S w) :
    Net 4 (w+3) [x,y]
      [x,y,fun s => x s - y s,flag w (fun s => (y s).ule (x s))] := by
  let ny : Word S w := fun s => ~~~(y s)
  have h₀ : Net 4 1 [x,y] [x,ny] := by
    apply Net.layer (by simp) (by simp)
    exact Layer.cons (Emit.copy (by simp)) (Layer.cons (Emit.inv (by simp)) Layer.nil)
  have h₁ := Net.carry hw x ny true w (by omega)
  have he : truncSum x ny true w = fun s => x s - y s := by
    funext s
    simp [truncSum, ny, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add,
      BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1), BitVec.add_assoc]
  have hf : flag w (fun s => BitVec.carry w (x s) (ny s) true) =
      flag w (fun s => (y s).ule (x s)) := by
    simp [ny, BitVec.ule_eq_carry]
  rw [he, hf] at h₁
  have h₂ : Net 4 1 [x,ny,fun s => x s - y s,flag w (fun s => (y s).ule (x s))]
      [x,y,fun s => x s - y s,flag w (fun s => (y s).ule (x s))] := by
    apply Net.layer (by simp) (by simp)
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons
    · have h := Emit.inv (A := [x,ny,fun s => x s - y s,flag w (fun s => (y s).ule (x s))])
        (x := ny) (by simp)
      simpa [ny] using h
    · exact Layer.copy (by simp)
  have h := Net.seq (Net.seq h₀ h₁) h₂
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end PathPrinting.Bits
