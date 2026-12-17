module

public import PathPrinting.BitCarry
public import PathPrinting.BitWord

@[expose] public section
namespace PathPrinting.Bits

theorem Net.saturate {S : Type} {w : ℕ} (hw : 0 < w) (x y z : Word S w) :
    Net 12 (3*w+16) [x,y,z]
      [x,y,fun s => y s - x s,flag w (fun s => (x s + z s).ule (y s)),
        fun s => if (x s + z s).ule (y s) then x s + z s else y s] := by
  let a : Word S w := fun s => x s + z s
  let r : Word S w := fun s => y s - x s
  let f : Word S w := flag w (fun s => (x s + z s).ule (y s))
  have h₀ : Net 12 1 [x,y,z] [x,z,x,y] :=
    Net.layer (by simp) (by simp) (Layer.copy (by simp))
  have h₁ : Net 12 (w+2) [x,z,x,y] [a,x,y] := by
    simpa [a] using ((Net.add hw x z).frame [x,y]).widen (e := 12) (by simp)
  have h₂ : Net 12 1 [a,x,y] [y,x,a] :=
    Net.layer (by simp) (by simp) (Layer.copy (by simp))
  have h₃ : Net 12 (w+3) [y,x,a]
      [y,x,r,flag w (fun s => (x s).ule (y s)),a] := by
    simpa [r] using ((Net.minus hw y x).frame [a]).widen (e := 12) (by simp)
  have h₄ : Net 12 1 [y,x,r,flag w (fun s => (x s).ule (y s)),a]
      [y,a,x,r] :=
    Net.layer (by simp) (by simp) (Layer.copy (by simp))
  have h₅ : Net 12 (w+3) [y,a,x,r]
      [y,a,fun s => y s - a s,f,x,r] := by
    simpa [f,a] using ((Net.minus hw y a).frame [x,r]).widen (e := 12) (by simp)
  have h₆ : Net 12 1 [y,a,fun s => y s - a s,f,x,r]
      [x,y,r,f,fun s => if (x s + z s).ule (y s) then a s else y s] := by
    apply Net.layer (by simp) (by simp)
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons (Emit.copy (by simp))
    apply Layer.cons
    · exact Emit.choose (Wire.flag hw (by simp [f])) (by simp) (by simp)
    · exact Layer.nil
  have h := Net.seq (Net.seq (Net.seq (Net.seq (Net.seq (Net.seq h₀ h₁) h₂) h₃) h₄) h₅) h₆
  apply Net.more (p := h) (by omega)

end PathPrinting.Bits
